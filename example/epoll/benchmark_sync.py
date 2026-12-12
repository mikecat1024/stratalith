"""Compare durable delta delivery and partial replay on different CPU counts.

Examples:
    Run inside the relay image from the repository root::

        python3 example/epoll/benchmark_sync.py --workers 1 2 --pairs 16 --history 128
"""

import argparse
import asyncio
import os
import re
import tempfile
import time
from collections.abc import Awaitable, Iterable
from dataclasses import dataclass
from pathlib import Path

from benchmark_echo import Client, ProcessSample, frame, positive_int

RELAY = Path("target/release/examples/sync_relay")
VERSION = b"STSY\x03"
WINDOW = 8


@dataclass
class Subscribers:
    target: bytes
    publisher: Client
    reader: Client

    @classmethod
    async def open(cls, port: int, index: int) -> "Subscribers":
        publisher, reader = await asyncio.gather(Client.open(port), Client.open(port))
        pair = cls(index.to_bytes(16, "big"), publisher, reader)
        for client in (pair.publisher, pair.reader):
            await pair.send(client, [pair.message(0)])
            await pair.expect(client, pair.message(1))
        return pair

    def message(self, tag: int, payload: bytes = b"") -> bytes:
        return VERSION + bytes([tag]) + self.target + payload

    async def send(self, client: Client, messages: Iterable[bytes]) -> None:
        client.writer.writelines(frame(2, message) for message in messages)
        await client.writer.drain()

    async def expect(self, client: Client, message: bytes) -> None:
        # Every sync frame in this workload fits in the short RFC 6455 encoding.
        expected = bytes([0x82, len(message)]) + message
        if await client.reader.readexactly(len(expected)) != expected:
            raise ValueError(f"unexpected sync reply for target {self.target.hex()}")

    def delta_id(self, sequence: int) -> bytes:
        return self.target + sequence.to_bytes(8, "little")

    async def publish(self, history: int) -> None:
        for first in range(0, history, WINDOW):
            ids = [
                self.delta_id(seq) for seq in range(first, min(first + WINDOW, history))
            ]
            deltas = [self.message(2, delta_id + b"edit") for delta_id in ids]
            await self.send(self.publisher, deltas)
            for delta_id, delta in zip(ids, deltas, strict=True):
                await self.expect(self.publisher, self.message(3, delta_id))
                await self.expect(self.reader, delta)

    async def replay(self, history: int, rounds: int) -> None:
        # Simulate a replica which retained every write except the last one.
        known = (
            self.delta_id(0) + (history - 2).to_bytes(8, "little")
            if history > 1
            else b""
        )
        subscription = self.message(0, known)
        missing = self.message(2, self.delta_id(history - 1) + b"edit")
        for first in range(0, rounds, WINDOW):
            count = min(WINDOW, rounds - first)
            await self.send(self.reader, [subscription] * count)
            for _ in range(count):
                await self.expect(self.reader, missing)
                await self.expect(self.reader, self.message(1))


async def measure(pid: int, operations: Iterable[Awaitable[None]], count: int) -> float:
    before = ProcessSample.read(pid)
    start = time.perf_counter()
    await asyncio.gather(*operations)
    elapsed = time.perf_counter() - start
    after = ProcessSample.read(pid)
    rate = count / elapsed
    cpu = (after.cpu_seconds - before.cpu_seconds) * 100 / elapsed
    print(f"ops/s={rate:.0f} cpu_pct={cpu:.1f} threads={after.threads}", flush=True)
    return rate


@dataclass(frozen=True)
class Workload:
    pairs: int
    history: int
    rounds: int


@dataclass(frozen=True)
class Rates:
    connect: float
    publish: float
    replay: float


async def run(cpus: list[int], workload: Workload, database: Path) -> Rates:
    server = await asyncio.create_subprocess_exec(
        "taskset",
        "--cpu-list",
        ",".join(map(str, cpus)),
        str(RELAY),
        "127.0.0.1:0",
        str(database),
        str(len(cpus)),
        stderr=asyncio.subprocess.PIPE,
    )
    try:
        assert server.stderr is not None
        line = await server.stderr.readline()
        match = re.match(rb"Listening on ws://127\.0\.0\.1:(\d+) ", line)
        if match is None:
            raise RuntimeError(f"relay startup failed: {line!r}")
        port = int(match[1])
        peers: list[Subscribers] = []
        start = time.perf_counter()
        for first in range(0, workload.pairs, 32):
            indices = range(first, min(first + 32, workload.pairs))
            peers.extend(
                await asyncio.gather(*(Subscribers.open(port, i) for i in indices))
            )
        connect = 2 * len(peers) / (time.perf_counter() - start)
        if ProcessSample.read(server.pid).threads != len(cpus):
            raise RuntimeError(
                "relay worker count differs from the requested CPU count"
            )
        prefix = f"cores={len(cpus)} connections={2 * len(peers)}"
        print(f"{prefix} connected_and_subscribed/s={connect:.0f}", flush=True)
        print(f"{prefix} publish ", end="", flush=True)
        publish = await measure(
            server.pid,
            (p.publish(workload.history) for p in peers),
            len(peers) * workload.history,
        )
        print(f"{prefix} replay ", end="", flush=True)
        replay = await measure(
            server.pid,
            (p.replay(workload.history, workload.rounds) for p in peers),
            len(peers) * workload.rounds,
        )
        await asyncio.gather(
            *(client.close() for p in peers for client in (p.publisher, p.reader))
        )
        return Rates(connect, publish, replay)
    finally:
        if server.returncode is None:
            server.terminate()
        await server.wait()


async def compare(counts: list[int], workload: Workload) -> None:
    cpus = sorted(os.sched_getaffinity(0))
    if max(counts) > len(cpus):
        raise ValueError(f"requested {max(counts)} cores, available {len(cpus)}")
    baseline = None
    for count in dict.fromkeys([1, *counts]):
        with tempfile.TemporaryDirectory() as directory:
            rates = await run(cpus[:count], workload, Path(directory) / "sync.sqlite3")
        if baseline is None:
            baseline = rates
        print(
            f"cores={count} connect_speedup={rates.connect / baseline.connect:.2f} "
            f"publish_speedup={rates.publish / baseline.publish:.2f} "
            f"replay_speedup={rates.replay / baseline.replay:.2f}",
            flush=True,
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", nargs="+", type=positive_int, default=[1, 2])
    parser.add_argument("--pairs", type=positive_int, default=16)
    parser.add_argument("--history", type=positive_int, default=128)
    parser.add_argument("--rounds", type=positive_int, default=64)
    args = parser.parse_args()
    workload = Workload(args.pairs, args.history, args.rounds)
    asyncio.run(asyncio.wait_for(compare(args.workers, workload), timeout=600))


if __name__ == "__main__":
    main()
