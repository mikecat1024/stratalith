from argparse import ArgumentParser
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer


class AssetServer(ThreadingHTTPServer):
    # Chrome can request six ES modules at once, exceeding the default backlog of five.
    request_queue_size = 32


def main() -> None:
    parser = ArgumentParser(description="Serve the web editor on localhost.")
    parser.add_argument("port", type=int)
    args = parser.parse_args()
    handler = partial(SimpleHTTPRequestHandler, directory="target/example")
    with AssetServer(("127.0.0.1", args.port), handler) as server:
        print(
            f"Serving the editor at http://127.0.0.1:{server.server_port}/", flush=True
        )
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
