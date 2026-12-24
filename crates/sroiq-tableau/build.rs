fn main() {
    for path in [
        "vendor/picosat/picosat.c",
        "vendor/picosat/picosat.h",
        "src/finite_model/sat_bridge.c",
    ] {
        println!("cargo:rerun-if-changed={path}");
    }
    cc::Build::new()
        .file("vendor/picosat/picosat.c")
        .file("src/finite_model/sat_bridge.c")
        .include("vendor/picosat")
        .define("NDEBUG", None)
        .define("NGETRUSAGE", None)
        .flag_if_supported("-std=c11")
        .flag_if_supported("/std:c11")
        .warnings(false)
        .compile("sroiq_candidate_sat");
}
