FROM rust:1.95-slim
RUN apt-get update \
    && apt-get install -y --no-install-recommends libsqlite3-dev python3 \
    && rm -rf /var/lib/apt/lists/* \
    && mkdir -p /data
WORKDIR /stratalith
COPY Cargo.toml Cargo.lock ./
COPY packages packages
COPY examples/markdown examples/markdown
COPY examples/web/wasm examples/web/wasm
COPY examples/epoll/benchmark*.py examples/epoll/
RUN cargo build --release --locked -p fluxlith-server --example echo \
    && cargo build --release --locked -p deltalith-relay
EXPOSE 9001
CMD ["target/release/deltalith-relay", "0.0.0.0:9001", "/data/sync.sqlite3"]
