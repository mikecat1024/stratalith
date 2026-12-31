from http.server import ThreadingHTTPServer


class AssetServer(ThreadingHTTPServer):
    # Chrome can request six ES modules at once, exceeding the default backlog of five.
    request_queue_size = 32
