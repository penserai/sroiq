fn main() -> std::process::ExitCode {
    sroiq_bench::frontier::main_entry(std::env::args().skip(1).collect())
}
