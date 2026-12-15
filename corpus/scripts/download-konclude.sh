#!/bin/sh
# Fetch a Konclude native binary into `.konclude/`, relative to the
# corpus root, so `bench-vs-konclude` (and any harness using
# `sroiq_bench::konclude::KoncludeInvocation::detect`) can find it at
# `<corpus>/.konclude/Konclude`.
#
# Konclude is the OWL 2 DL state of the art (the standing ORE
# consistency/classification/realisation champion). Unlike HermiT/ELK,
# it is a native C++ binary — no JVM, no classpath, and crucially no
# ~250 ms cold-start in the measured wall-clock. That is exactly why
# wiring it in is the gate for any "matches/beats SOTA" claim
# (see docs/design/sroiq-reasoner/REVIEW_AND_EXPANSION_2026-05.md §III).
#
# Release asset names are platform- and version-specific and change
# between releases, so the robust path is to pass the full archive URL
# via KONCLUDE_URL. Absent that, this script makes a best-effort guess
# at the asset name for the current platform and, if that fails, prints
# the manual options (direct download + Docker). Mirrors the
# fallback-and-warn philosophy of download-hermit.sh.
#
# Overrides:
#   KONCLUDE_URL      full URL to a Konclude release .zip (most robust)
#   KONCLUDE_VERSION  release tag (default below)

set -u

KONCLUDE_VERSION="${KONCLUDE_VERSION:-v0.7.0-1138}"
RELEASES="https://github.com/konclude/Konclude/releases"

corpus_dir="$(cd "$(dirname "$0")/.." && pwd)"
konclude_dir="$corpus_dir/.konclude"
binary="$konclude_dir/Konclude"

mkdir -p "$konclude_dir"

if [ -x "$binary" ]; then
    echo "Konclude already present at $binary"
    "$binary" --version 2>/dev/null || true
    exit 0
fi

print_manual_instructions() {
    cat >&2 <<EOF

Could not auto-install Konclude. Choose one of:

  1. Direct download — pick your platform's archive from
       $RELEASES/tag/$KONCLUDE_VERSION
     unzip it, and copy the 'Konclude' binary to:
       $binary
     then: chmod +x "$binary"

  2. Re-run with an explicit URL:
       KONCLUDE_URL="<archive .zip url>" $0

  3. Docker (no local binary needed):
       docker pull konclude/konclude
     and point the driver at a wrapper via KONCLUDE_BIN, or run the
     image directly in the harness.

  4. Already have it elsewhere? Skip this script entirely:
       export KONCLUDE_BIN=/path/to/Konclude

The bench binaries are skip-friendly: without a resolvable binary they
print a short message and exit 0, so CI stays green either way.
EOF
}

# Guess the platform asset substring Konclude uses in its release names.
# Grep pattern matching this platform's release asset name. Konclude embeds the
# compiler + Qt version in the asset name (e.g.
# `Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10.zip`), which is why a
# hand-built name does not work — we resolve the real URL from the release API.
platform_asset_pattern() {
    case "$(uname -s)" in
        Linux)  echo 'Linux-x64-GCC' ;;
        Darwin) echo 'OSX-x64' ;;       # x64-only; runs under Rosetta 2 on arm64
        *)      echo 'Windows-x64' ;;
    esac
    [ "$(uname -m)" = "arm64" ] && \
        echo "note: arm64 host — the macOS Konclude build is x64 (runs under Rosetta 2; use native Linux for decisive timing)." >&2
}

# Resolve a release asset's browser_download_url from the GitHub API by name
# pattern, without requiring jq. Prefers `gh` (auth + rate limits), falls back
# to curl against the public API.
resolve_asset_url() { # version-tag, name-grep-pattern
    _api="repos/konclude/Konclude/releases/tags/$1"
    if command -v gh >/dev/null 2>&1; then
        gh api "$_api" 2>/dev/null \
            | grep -o '"browser_download_url": *"[^"]*"' \
            | sed 's/.*"\(https[^"]*\)"/\1/' \
            | grep -E "$2" | head -n 1
    elif command -v curl >/dev/null 2>&1; then
        curl -fsSL "https://api.github.com/$_api" 2>/dev/null \
            | grep -o '"browser_download_url": *"[^"]*"' \
            | sed 's/.*"\(https[^"]*\)"/\1/' \
            | grep -E "$2" | head -n 1
    fi
}

url="${KONCLUDE_URL:-}"
if [ -z "$url" ]; then
    pattern="$(platform_asset_pattern)"
    echo "Resolving Konclude $KONCLUDE_VERSION asset matching '$pattern' from the GitHub release..."
    url="$(resolve_asset_url "$KONCLUDE_VERSION" "$pattern")"
    if [ -n "$url" ]; then
        echo "  $url"
    else
        echo "Could not resolve the asset URL automatically." >&2
    fi
fi

if [ -z "$url" ]; then
    print_manual_instructions
    exit 0
fi

if ! command -v curl >/dev/null 2>&1; then
    echo "warning: 'curl' not found on PATH." >&2
    print_manual_instructions
    exit 0
fi
if ! command -v unzip >/dev/null 2>&1; then
    echo "warning: 'unzip' not found on PATH." >&2
    print_manual_instructions
    exit 0
fi

tmp_zip="$konclude_dir/konclude-download.zip"
echo "Downloading Konclude..."
if ! curl -fL -o "$tmp_zip" "$url"; then
    echo "warning: download failed from $url" >&2
    rm -f "$tmp_zip"
    print_manual_instructions
    exit 0
fi

# Zip-slip guard: refuse any member with an absolute path or a '..' component
# BEFORE extracting, so a malicious/corrupt archive can't write outside
# .konclude/. Defense-in-depth — modern unzip also refuses, but don't rely on
# it. `unzip -Z1` lists member names one per line with no metadata columns.
if unzip -Z1 "$tmp_zip" 2>/dev/null | grep -qE '(^/|(^|/)\.\.(/|$))'; then
    echo "warning: archive contains unsafe member paths (absolute or '..'); refusing to extract." >&2
    rm -f "$tmp_zip"
    print_manual_instructions
    exit 0
fi

echo "Extracting..."
unzip -o -q "$tmp_zip" -d "$konclude_dir" || {
    echo "warning: unzip failed" >&2
    rm -f "$tmp_zip"
    print_manual_instructions
    exit 0
}
rm -f "$tmp_zip"

# Locate the extracted Konclude executable (archives nest it under a
# versioned directory) and copy it to the canonical path. Sort so the choice
# is deterministic if the archive happens to contain more than one match.
found="$(find "$konclude_dir" -type f -name 'Konclude' 2>/dev/null | LC_ALL=C sort | head -n 1)"
if [ -z "$found" ]; then
    echo "warning: no 'Konclude' executable found in the archive." >&2
    print_manual_instructions
    exit 0
fi
if [ "$found" != "$binary" ]; then
    cp "$found" "$binary"
fi
chmod +x "$binary"

echo "Konclude installed at $binary"
"$binary" --version 2>/dev/null || true
