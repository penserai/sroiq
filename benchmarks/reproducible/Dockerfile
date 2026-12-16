FROM rust:1.88-slim-bookworm

RUN apt-get update && apt-get install -y --no-install-recommends \
        build-essential \
        gzip \
        coreutils \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /workspace
COPY . /workspace

RUN cargo build --release --locked -p sroiq-bench --bin bench_reproducible_corpus

ENTRYPOINT ["/workspace/benchmarks/reproducible/run_suite.sh"]
