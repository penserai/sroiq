# JVM (Java / JNI) Example

Standalone Maven Java project invoking **SROIQ** directly in-process over JNI (`org.penserai.sroiq:sroiq-jni`, zero subprocesses, Apache-2.0).

## Run from This Repository

```bash
# 1. Build the native Rust JNI shared library
cargo build --release -p sroiq-jni

# 2. Install the Java JNI adapter into your local Maven repository
(cd java && mvn -B install -DskipTests)

# 3. Run the Java example pointing at the compiled native library
cd examples/jvm
mvn -B compile exec:java -Dsroiq.jni.path=../../target/release
```

Alternatively, download the prebuilt `sroiq-jni-<version>.jar` and `libsroiq_jni.{dylib,so,dll}` from [GitHub Releases](https://github.com/penserai/sroiq/releases/latest) and pass `-Dsroiq.jni.path=/path/to/libsroiq_jni.*`.
