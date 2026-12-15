#!/bin/sh
# Select a complete JDK for corpus scripts. On macOS, /usr/bin/java may be
# only the launcher stub while Homebrew's keg-only JDK is fully operational.

resolved_java_home=""
try_java_home() {
    candidate="$1"
    if [ -x "$candidate/bin/java" ] && [ -x "$candidate/bin/javac" ]; then
        resolved_java_home="$candidate"
    fi
}

try_java_home "${SROIQ_JAVA_HOME:-}"
[ -n "$resolved_java_home" ] || try_java_home "${JAVA_HOME:-}"
[ -n "$resolved_java_home" ] || try_java_home "/opt/homebrew/opt/openjdk@17/libexec/openjdk.jdk/Contents/Home"
[ -n "$resolved_java_home" ] || try_java_home "/usr/local/opt/openjdk@17/libexec/openjdk.jdk/Contents/Home"
[ -n "$resolved_java_home" ] || try_java_home "/opt/homebrew/opt/openjdk/libexec/openjdk.jdk/Contents/Home"
[ -n "$resolved_java_home" ] || try_java_home "/usr/local/opt/openjdk/libexec/openjdk.jdk/Contents/Home"
unset candidate

if [ -n "$resolved_java_home" ]; then
    JAVA_HOME="$resolved_java_home"
    JAVA_BIN="$JAVA_HOME/bin/java"
    JAVAC_BIN="$JAVA_HOME/bin/javac"
    export JAVA_HOME JAVA_BIN JAVAC_BIN
    PATH="$JAVA_HOME/bin:$PATH"
    export PATH
elif command -v java >/dev/null 2>&1 \
    && command -v javac >/dev/null 2>&1 \
    && java -version >/dev/null 2>&1 \
    && javac -version >/dev/null 2>&1; then
    JAVA_BIN="$(command -v java)"
    JAVAC_BIN="$(command -v javac)"
    export JAVA_BIN JAVAC_BIN
else
    echo "error: no working JDK found; set SROIQ_JAVA_HOME or JAVA_HOME" >&2
    return 1 2>/dev/null || exit 1
fi
