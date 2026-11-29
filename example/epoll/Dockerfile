FROM rust:1.95-slim
RUN apt-get update \
    && apt-get install -y --no-install-recommends libsqlite3-dev python3 \
    && rm -rf /var/lib/apt/lists/* \
    && mkdir -p /data
WORKDIR /stratalith
COPY Cargo.toml Cargo.lock ./
COPY crates crates
COPY example/epoll/benchmark.py example/epoll/benchmark.py
RUN cargo build --release --locked -p stratalith-websocket-server --example echo \
    && cargo build --release --locked -p stratalith-sync --example sync_relay
EXPOSE 9001
CMD ["target/release/examples/sync_relay", "0.0.0.0:9001", "/data/sync.sqlite3"]
