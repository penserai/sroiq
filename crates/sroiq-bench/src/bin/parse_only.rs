//! Parse-only loop, suitable for `sample(1)` profiling — runs OFN parse
//! N times against the same source slice so a 5-second sample window
//! lands inside the parser hot path. No tableau, no compile.

fn main() {
    let path = std::env::args()
        .nth(1)
        .expect("usage: parse-only <file.ofn>");
    let iters: usize = std::env::args()
        .nth(2)
        .and_then(|s| s.parse().ok())
        .unwrap_or(8);
    let text = std::fs::read_to_string(&path).expect("read file");
    eprintln!("loaded {} bytes", text.len());
    let t = std::time::Instant::now();
    for _ in 0..iters {
        let ont = sroiq_io::ofn::parse(&text).expect("parse");
        std::hint::black_box(ont);
    }
    let elapsed = t.elapsed();
    eprintln!(
        "{} iters in {:?} ({:?} per iter)",
        iters,
        elapsed,
        elapsed / (iters as u32)
    );
}
