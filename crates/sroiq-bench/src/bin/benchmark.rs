//! Correctness-coupled cold-process benchmarking. See `benchmark --help`.
fn main() -> std::process::ExitCode {
    sroiq_bench::acceptance::main_entry(std::env::args().skip(1).collect())
}
