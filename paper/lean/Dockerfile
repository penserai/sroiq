# Reproducible pinned Lean 4 verification environment (zero Mathlib)
FROM debian:bookworm-slim

ARG LEAN_VERSION=4.36.0
ARG TARGETARCH

RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl unzip zstd bash && \
    rm -rf /var/lib/apt/lists/* && \
    ARCH=$([ "${TARGETARCH:-$(dpkg --print-architecture)}" = "arm64" ] && echo "linux_aarch64" || echo "linux") && \
    curl -fsSL "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/lean-${LEAN_VERSION}-${ARCH}.tar.zst" \
      -o /tmp/lean.tar.zst && \
    mkdir -p /opt/lean && \
    tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1 && \
    rm -f /tmp/lean.tar.zst

ENV PATH="/opt/lean/bin:${PATH}"
WORKDIR /workspace
CMD ["./verify.sh"]
