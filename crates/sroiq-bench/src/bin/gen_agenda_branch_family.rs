use sroiq_bench::agenda_branch_family::{Expected, render};
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let Some(names) = args.next() else {
        eprintln!("usage: gen-agenda-branch-family ORIGINAL_NAMES sat|late-unsat");
        return ExitCode::from(2);
    };
    let Some(expected) = args.next() else {
        eprintln!("usage: gen-agenda-branch-family ORIGINAL_NAMES sat|late-unsat");
        return ExitCode::from(2);
    };
    if args.next().is_some() {
        eprintln!("too many arguments");
        return ExitCode::from(2);
    }
    let names = match names.parse() {
        Ok(names) => names,
        Err(_) => {
            eprintln!("ORIGINAL_NAMES must be an integer");
            return ExitCode::from(2);
        }
    };
    let expected = match expected.parse::<Expected>() {
        Ok(expected) => expected,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::from(2);
        }
    };
    match render(names, expected) {
        Ok(source) => {
            print!("{source}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}
