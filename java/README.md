# SROIQ JVM JNI Adapter (`sroiq-jni`)

Pure **Apache-2.0**, zero-subprocess, in-process JNI bindings exposing the Rust **SROIQ** OWL 2 DL reasoner to Java, Kotlin, Scala, and any JVM language (JDK 11+).

## Building from Source

```bash
# 1. Build the native Rust JNI shared library (libsroiq_jni.{dylib,so,dll})
cargo build --release -p sroiq-jni

# 2. Build & run the Java JNI test suite against the compiled native library
cd java
mvn -B test -Dsroiq.jni.path=../target/release
```

## Using Prebuilt Release Artifacts

Every [GitHub Release](https://github.com/penserai/sroiq/releases/latest) ships:
- `sroiq-jni-<version>.jar`
- Native `sroiq_jni` shared libraries for Linux (`x86_64`, `aarch64`), macOS (`aarch64`, `x86_64`), and Windows (`x86_64`).

Pass the directory (or exact file path) containing `libsroiq_jni.{so,dylib,dll}` via `-Dsroiq.jni.path=...`, `SROIQ_JNI_PATH`, or `-Djava.library.path=...`:

```java
import java.nio.file.Path;
import org.penserai.sroiq.ClassificationResult;
import org.penserai.sroiq.SroiqReasoner;

try (SroiqReasoner reasoner = SroiqReasoner.fromFile(Path.of("examples/ontologies/family.ofn"))) {
    ClassificationResult hierarchy = reasoner.classify();
    System.out.println("Consistent: " + hierarchy.isConsistent());
    System.out.println("Dog ⊑ Animal: " + hierarchy.isSubclass(
            "http://example.org/family#Dog",
            "http://example.org/family#Animal"));
}
```

See [`../examples/jvm/`](../examples/jvm/README.md) for a complete runnable Maven example.
