"""Measure the Linux echo server over loopback, including disconnect churn.

Examples:
    Run in the relay container from the repository root::

        python3 examples/epoll/benchmark_echo.py --clients 512 --rounds 20 --cycles 4
"""

import argparse
import asyncio
import base64
import hashlib
import math
import os
import time
from dataclasses import dataclass
from pathlib import Path

ECHO = Path("target/release/examples/echo")
GUID = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"


@dataclass(frozen=True)
class ProcessSample:
    threads: int
    fds: int
    rss_kib: int
    peak_rss_kib: int
    cpu_seconds: float

    @classmethod
    def read(cls, pid: int) -> "ProcessSample":
        proc = Path("/proc") / str(pid)
        status = dict(
            line.split(":", 1) for line in (proc / "status").read_text().splitlines()
        )
        # Fields after the parenthesized comm start at field 3 (state).
        stat = (proc / "stat").read_text().rsplit(")", 1)[1].split()
        ticks = int(stat[11]) + int(stat[12])
        return cls(
            int(status["Threads"]),
            len(list((proc / "fd").iterdir())),
            int(status["VmRSS"].split()[0]),
            int(status["VmHWM"].split()[0]),
            ticks / os.sysconf("SC_CLK_TCK"),
        )


def frame(opcode: int, payload: bytes) -> bytes:
    mask = os.urandom(4)
    masked = bytes(value ^ mask[index % 4] for index, value in enumerate(payload))
    # The benchmark sends fixed short messages.
    return bytes([0x80 | opcode, 0x80 | len(payload)]) + mask + masked


@dataclass
class Client:
    reader: asyncio.StreamReader
    writer: asyncio.StreamWriter

    @classmethod
    async def open(cls, port: int) -> "Client":
        reader, writer = await asyncio.open_connection("127.0.0.1", port)
        key = base64.b64encode(os.urandom(16))
        request = (
            b"GET / HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\n"
            b"Connection: Upgrade\r\nSec-WebSocket-Version: 13\r\nSec-WebSocket-Key: "
            + key
            + b"\r\n\r\n"
        )
        writer.write(request)
        await writer.drain()
        head = await reader.readuntil(b"\r\n\r\n")
        accept = base64.b64encode(
            hashlib.sha1(key + GUID, usedforsecurity=False).digest()
        )
        if (
            not head.startswith(b"HTTP/1.1 101 ")
            or b"Sec-WebSocket-Accept: " + accept not in head
        ):
            raise ValueError("invalid opening handshake")
        return cls(reader, writer)

    async def measure(self, client: int, rounds: int) -> list[float]:
        latencies = []
        for sequence in range(rounds):
            payload = client.to_bytes(8, "big") + sequence.to_bytes(8, "big")
            request = frame(2, payload)
            start = time.perf_counter()
            self.writer.write(request)
            await self.writer.drain()
            response = await self.reader.readexactly(2 + len(payload))
            latencies.append((time.perf_counter() - start) * 1000)
            if response != b"\x82\x10" + payload:
                raise ValueError("invalid echo")
        return latencies

    async def close(self) -> None:
        self.writer.write(frame(8, b""))
        await self.writer.drain()
        if await self.reader.readexactly(2) != b"\x88\x00" or await self.reader.read(1):
            raise ValueError("invalid closing handshake")
        self.writer.close()
        await self.writer.wait_closed()


async def benchmark(clients: int, rounds: int, cycles: int) -> None:
    server = await asyncio.create_subprocess_exec(
        str(ECHO), "127.0.0.1:0", stderr=asyncio.subprocess.PIPE
    )
    try:
        assert server.stderr is not None
        address = await server.stderr.readline()
        port = int(address.strip().rsplit(b":", 1)[1])
        # Complete a warmup round so the epoll fd is present in the baseline.
        warmup = await Client.open(port)
        await warmup.close()
        baseline = ProcessSample.read(server.pid)
        print(f"baseline_fds={baseline.fds} baseline_rss_KiB={baseline.rss_kib}")
        for cycle in range(1, cycles + 1):
            peers: list[Client] = []
            for offset in range(0, clients, 64):
                peers.extend(
                    await asyncio.gather(
                        *(Client.open(port) for _ in range(min(64, clients - offset)))
                    )
                )
            before = ProcessSample.read(server.pid)
            start = time.perf_counter()
            samples = await asyncio.gather(
                *(peer.measure(index, rounds) for index, peer in enumerate(peers))
            )
            elapsed = time.perf_counter() - start
            active = ProcessSample.read(server.pid)
            if active.threads != 1 or active.fds != baseline.fds + clients:
                raise RuntimeError(
                    f"unexpected active server resource counts: {active}"
                )
            latency = sorted(value for group in samples for value in group)
            cpu = (active.cpu_seconds - before.cpu_seconds) * 100 / elapsed
            await asyncio.gather(*(peer.close() for peer in peers))
            idle = ProcessSample.read(server.pid)
            if idle.fds != baseline.fds:
                raise RuntimeError(
                    f"fds after close: {idle.fds}, expected {baseline.fds}"
                )
            print(
                f"cycle={cycle} clients={clients} threads={active.threads} "
                f"echoes/s={len(latency) / elapsed:.0f} "
                f"rtt_p50_ms={latency[math.ceil(len(latency) * 0.50) - 1]:.2f} "
                f"rtt_p99_ms={latency[math.ceil(len(latency) * 0.99) - 1]:.2f} "
                f"cpu_pct={cpu:.1f} rss_KiB={active.rss_kib} "
                f"peak_rss_KiB={active.peak_rss_kib} "
                f"idle_rss_KiB={idle.rss_kib} idle_fds={idle.fds}",
                flush=True,
            )
    finally:
        if server.returncode is None:
            server.terminate()
        await server.wait()


def positive_int(value: str) -> int:
    parsed = int(value)
    if parsed < 1:
        raise argparse.ArgumentTypeError("must be positive")
    return parsed


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clients", type=positive_int, default=512)
    parser.add_argument("--rounds", type=positive_int, default=20)
    parser.add_argument("--cycles", type=positive_int, default=4)
    args = parser.parse_args()
    asyncio.run(
        asyncio.wait_for(benchmark(args.clients, args.rounds, args.cycles), timeout=600)
    )


if __name__ == "__main__":
    main()
