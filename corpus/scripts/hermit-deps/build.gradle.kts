// Resolve HermiT + OWLAPI transitive deps and copy every resolved jar
// into `.hermit/`. Driven by `download-hermit.sh` when Gradle is
// available; the resulting flat directory of jars is picked up by
// `bench-vs-hermit`'s classpath-glob in `hermit.rs::classify_timed`.
//
// Run via:
//   cd sroiq/corpus/scripts/hermit-deps && gradle copyHermitDeps
//
// HERMIT_VERSION / OWLAPI_VERSION can be overridden via -P; defaults
// match `download-hermit.sh`.

plugins {
    base
}

repositories {
    mavenCentral()
}

val hermitVersion = project.findProperty("hermitVersion") as String? ?: "1.4.5.519"
val owlapiVersion = project.findProperty("owlapiVersion") as String? ?: "5.1.20"
val elkVersion = project.findProperty("elkVersion") as String? ?: "0.6.0"

val hermitDeps by configurations.creating

// Keep the distribution and component jars on the same OWLAPI version.
dependencyLocking {
    lockAllConfigurations()
}

configurations.all {
    resolutionStrategy.eachDependency {
        if (requested.group == "net.sourceforge.owlapi" && requested.name.startsWith("owlapi-")) {
            useVersion(owlapiVersion)
        }
    }
    // Gradle 9 requires explicit attributes to disambiguate variant
    // selection for several modern artefacts:
    //   - Guava publishes android/jre variants → pin standard-jvm
    //   - Caffeine publishes external/shadowed → prefer external
    attributes {
        attribute(
            org.gradle.api.attributes.java.TargetJvmEnvironment.TARGET_JVM_ENVIRONMENT_ATTRIBUTE,
            objects.named(
                org.gradle.api.attributes.java.TargetJvmEnvironment::class.java,
                org.gradle.api.attributes.java.TargetJvmEnvironment.STANDARD_JVM,
            ),
        )
        attribute(
            org.gradle.api.attributes.Bundling.BUNDLING_ATTRIBUTE,
            objects.named(
                org.gradle.api.attributes.Bundling::class.java,
                org.gradle.api.attributes.Bundling.EXTERNAL,
            ),
        )
    }
}

dependencies {
    // HermiT and ELK share a pinned OWLAPI 5.1.20 graph. Version
    // alignment above prevents a 5.1.9 distribution shadowing 5.1.20
    // component jars during OWLAPI's service-provider initialization.
    hermitDeps("net.sourceforge.owlapi:org.semanticweb.hermit:$hermitVersion")
    // ELK reasoner with OWLAPI binding (Phase 15 — head-to-head EL).
    // ELK 0.6.0 (io.github.liveontologies) is the modern fork compiled
    // against OWLAPI 5; the legacy org.semanticweb.elk:elk-owlapi:0.4.3
    // is OWLAPI 4 and breaks on OWLAPI 5's removed constructors.
    hermitDeps("io.github.liveontologies:elk-owlapi:$elkVersion")
    // OWLAPI 5.x's `IRI` interface extends `org.apache.commons.rdf.api.IRI`.
    // Without this on the classpath, javac fails to fully resolve `IRI`
    // when compiling HermitDriver.java (the imported class's parent
    // interfaces are unreachable).
    hermitDeps("org.apache.commons:commons-rdf-api:0.5.0")
    // slf4j-nop quiets the "no SLF4J provider" warning at runtime;
    // not strictly required but makes the bench output cleaner.
    hermitDeps("org.slf4j:slf4j-nop:2.0.17")
}

// Resolve at script-evaluation time so we can use a deterministic
// destination dir. `rootDir` is this build script's directory
// (sroiq/corpus/scripts/hermit-deps/); `.hermit/` lives at
// sroiq/corpus/.hermit/, two levels up.
val targetDir = file("${rootDir}/../../.hermit")

tasks.register<Sync>("copyHermitDeps") {
    description = "Copy resolved HermiT + OWLAPI transitive deps to .hermit/"
    from(hermitDeps)
    into(targetDir)
    // Rename the two canonical jars so `HermitInvocation::detect()` in
    // `hermit.rs` finds them at the paths it expects. Every other dep
    // keeps its versioned filename — `classify_timed`'s classpath-glob
    // picks them up by extension.
    rename { name ->
        when {
            name.startsWith("org.semanticweb.hermit-") -> "HermiT.jar"
            name.startsWith("owlapi-distribution-") -> "owlapi.jar"
            else -> name
        }
    }
}
