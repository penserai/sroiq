// Resolve Openllet (the maintained Pellet 2.x fork, OWLAPI 5 port) +
// its transitive deps and copy every resolved jar into `.openllet/`.
// Driven by `download-openllet.sh`; the resulting flat directory of
// jars is the classpath for `OpenlletDriver.java` (see that file's
// header). Mirrors `hermit-deps/` — kept as a SEPARATE directory so
// the two reasoners' OWLAPI trees can't version-skew each other.
//
// Run via:
//   cd sroiq/corpus/scripts/openllet-deps && gradle copyOpenlletDeps
//
// OPENLLET_VERSION can be overridden via -PopenlletVersion.

plugins {
    base
}

repositories {
    mavenCentral()
}

val openlletVersion = project.findProperty("openlletVersion") as String? ?: "2.6.5"

val owlapiVersion = project.findProperty("owlapiVersion") as String? ?: "5.1.20"

val openlletDeps by configurations.creating

dependencyLocking {
    lockAllConfigurations()
}

configurations.all {
    resolutionStrategy.eachDependency {
        if (requested.group == "net.sourceforge.owlapi" && requested.name.startsWith("owlapi-")) {
            useVersion(owlapiVersion)
        }
    }
    // Same Gradle-9 variant disambiguation the hermit-deps build needs
    // (guava android/jre, caffeine external/shadowed).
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
    // Openllet is the OWLAPI-5 port of Pellet 2 — same tableau
    // algorithm lineage, maintained coordinates on Maven Central.
    openlletDeps("com.github.galigator.openllet:openllet-owlapi:$openlletVersion")
    // OWLAPI 5.x's `IRI` extends `org.apache.commons.rdf.api.IRI`;
    // javac needs the parent interface reachable to compile the driver.
    openlletDeps("org.apache.commons:commons-rdf-api:0.5.0")
    // Quiet the "no SLF4J provider" runtime warning.
    openlletDeps("org.slf4j:slf4j-nop:2.0.17")
}

val targetDir = file("${rootDir}/../../.openllet")

tasks.register<Sync>("copyOpenlletDeps") {
    description = "Copy resolved Openllet + OWLAPI transitive deps to .openllet/"
    from(openlletDeps)
    into(targetDir)
    duplicatesStrategy = DuplicatesStrategy.EXCLUDE
}
