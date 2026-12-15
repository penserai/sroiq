fn main() -> std::process::ExitCode {
    sroiq_bench::expression_discovery::main_entry(std::env::args().skip(1).collect())
}
