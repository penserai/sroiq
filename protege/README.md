# SROIQ Protégé 5.6+ Reasoner Plugin

An Apache-2.0 OSGi reasoner plugin for **Protégé Desktop 5.6.x** powered by the native pure-Rust **SROIQ** OWL 2 DL reasoner.

## Installation

1. **Install the native `sroiq` CLI binary:**
   - Download the prebuilt archive for your platform (`macOS arm64`, `Linux x86_64/arm64`, or `Windows x86_64`) from [GitHub Releases](https://github.com/penserai/sroiq/releases/latest) and place `sroiq` on your `PATH` (or in `~/.sroiq/bin/sroiq`).
   - Or install from crates.io: `cargo install sroiq-cli`.
2. **Install the Protégé plugin JAR:**
   - Download `sroiq-protege-<version>.jar` from [GitHub Releases](https://github.com/penserai/sroiq/releases/latest).
   - Copy it into your Protégé `plugins/` directory:
     - **macOS:** `/Applications/Protégé.app/Contents/Java/plugins/` (or `~/Library/Preferences/org.protege/plugins/`)
     - **Linux / Windows:** `<protege-dir>/plugins/`
3. **Start Protégé** and select **Reasoner → SROIQ**, then **Reasoner → Start reasoner**.

## Configuration

| JVM Property | Environment Variable | Default | Purpose |
|---|---|---|---|
| `-Dsroiq.bin=/path/to/sroiq` | `SROIQ_BIN` | Auto-discovered (`~/.sroiq/bin/sroiq`, `~/.cargo/bin/sroiq`, `/opt/homebrew/bin/sroiq`, `PATH`) | Path to native `sroiq` CLI binary |
| `-Dsroiq.timeout.seconds=300` | `SROIQ_TIMEOUT_SECONDS` | `300` | Maximum seconds per reasoning snapshot |

## Supported Inferences

- Ontology consistency & unsatisfiable classes
- Complete named-class hierarchy (direct & transitive super/subclasses, equivalence classes)
- Object property hierarchy & inverse object properties
- Data property hierarchy
- Full ABox realization (direct & inferred individual types, instances of named classes, `owl:sameAs` & `owl:differentFrom`)
- Named subsumption & class-assertion entailment checks

## Building from Source

Requires JDK 11+ and Maven 3.8+:

```bash
cd protege
mvn clean package
# OSGi bundle written to target/sroiq-protege-0.1.1.jar
```
