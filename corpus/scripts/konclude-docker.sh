#!/bin/sh
# Docker wrapper that presents the `konclude/konclude` image as if it were the
# native Konclude CLI, so the benchmark harness can drive it unchanged:
#
#   KONCLUDE_BIN=sroiq/corpus/scripts/konclude-docker.sh \
#     cargo run --release -p sroiq-bench --bin reasoner-agreement
#
# `sroiq_bench::konclude::KoncludeInvocation` invokes
#   Konclude <command> -i <INPUT> -o <OUTPUT> [-w <N>]
# with absolute host paths. This wrapper mounts the host directories that
# contain INPUT and OUTPUT into the container and rewrites those two paths to
# their in-container locations, then runs the image.
#
# Portability is the point: this same wrapper runs Konclude NATIVELY on an
# x86_64 Docker host (CI runner / cloud Linux) — which is where a decisive
# TIMING comparison belongs.
#
# ⚠️ On an arm64 host (Apple silicon) the amd64 image is EMULATED (QEMU, or
# Docker Desktop's Rosetta), plus per-invocation container start-up. So timing
# here is NOT native and is generally WORSE than the Rosetta-native binary;
# use this on arm64 for correctness/reproducibility, x86_64 for timing.
#
# Env overrides:
#   KONCLUDE_DOCKER_IMAGE     (default: konclude/konclude)
#   KONCLUDE_DOCKER_PLATFORM  (default: linux/amd64)
#
# Limitation: assumes the -i/-o paths contain no whitespace (true for the
# corpus + std temp dirs the harness uses).

set -u

IMAGE="${KONCLUDE_DOCKER_IMAGE:-konclude/konclude}"
PLATFORM="${KONCLUDE_DOCKER_PLATFORM:-linux/amd64}"

mounts=""
rewritten=""
mounted=""   # space-separated "hostdir|containerdir" pairs (no whitespace in dirs)

while [ $# -gt 0 ]; do
    case "$1" in
        -i|-o)
            flag="$1"
            hostpath="$2"
            shift 2
            hostdir="$(cd "$(dirname "$hostpath")" 2>/dev/null && pwd)"
            if [ -z "$hostdir" ]; then
                echo "konclude-docker: cannot resolve directory of '$hostpath'" >&2
                exit 2
            fi
            base="$(basename "$hostpath")"
            # Reuse an existing mount for this host dir, else assign a new one.
            cdir=""
            for pair in $mounted; do
                case "$pair" in
                    "$hostdir|"*) cdir="${pair#*|}"; break ;;
                esac
            done
            if [ -z "$cdir" ]; then
                n=0
                for _ in $mounted; do n=$((n + 1)); done
                cdir="/work$n"
                mounted="$mounted $hostdir|$cdir"
                mounts="$mounts -v $hostdir:$cdir"
            fi
            rewritten="$rewritten $flag $cdir/$base"
            ;;
        *)
            rewritten="$rewritten $1"
            shift
            ;;
    esac
done

# Word-splitting on $mounts / $rewritten is intentional (they are flag lists).
# shellcheck disable=SC2086
exec docker run --rm --platform "$PLATFORM" $mounts "$IMAGE" $rewritten
