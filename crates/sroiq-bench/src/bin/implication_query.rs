//! Bounded original-source implication/proof diagnostic, not a classifier.
use serde_json::json;
use sroiq_tableau::implication::{CheckedProgram, ImplicationLimits};
use std::{sync::Arc, time::Instant};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 2 {
        return Err("usage: implication-query INPUT.ofn REPORT.json".into());
    }
    let bytes = std::fs::read_to_string(&args[0])?;
    let source = Arc::new(sroiq_io::ofn::parse(&bytes).map_err(|e| format!("{e:?}"))?);
    let begin = Instant::now();
    let result = CheckedProgram::build(Arc::clone(&source), ImplicationLimits::default(), None);
    let elapsed = begin.elapsed().as_secs_f64();
    let report = match result {
        Err(miss) => json!({"input":args[0],"miss":format!("{miss:?}"),"seconds":elapsed}),
        Ok(p) => {
            let s = p.stats();
            json!({"input":args[0],"seconds":elapsed,"nodes":s.nodes,"edges":s.edges,"work":s.work,"charged_bytes":s.charged_bytes,
            "pairs":p.named_pairs().iter().map(|&(a,b)|vec![source.interner().resolve_concept(a).unwrap(),source.interner().resolve_concept(b).unwrap()]).collect::<Vec<_>>(),
            "instances":p.named_instances().iter().map(|&(i,c)|vec![source.interner().resolve_concept(c).unwrap(),source.interner().resolve_individual(i).unwrap()]).collect::<Vec<_>>()})
        }
    };
    std::fs::write(&args[1], serde_json::to_vec_pretty(&report)?)?;
    println!(
        "{}",
        json!({"report":args[1],"seconds":elapsed,"pairs":report["pairs"].as_array().map(Vec::len),"miss":report.get("miss")})
    );
    Ok(())
}
