fn main() -> std::process::ExitCode {
    sroiq_bench::discovery::main_entry(std::env::args().skip(1).collect())
}
