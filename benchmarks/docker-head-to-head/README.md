# Dockerized Head-to-Head Competitor Benchmark Harness

Reproducible benchmark suite comparing **SROIQ** on identical hardware against:
- **Konclude v0.7.0** (ORE OWL 2 DL champion)
- **HermiT 1.4.5** (JVM hypertableau OWL 2 DL reasoner)
- **ELK 0.6.0** (JVM consequence-based OWL 2 EL reasoner)
- **Ontotext GraphDB Free 10.8.1** (`owl2-rl-optimized` enterprise triple store)
- **OpenLink Virtuoso Open-Source 7** (enterprise SPARQL 1.1 triple store)
- **Ontop 5.2.1** (VKG / OBDA SPARQL-to-SQL engine, `--profile obda`)

## Reproduce

```bash
# 1. Start Dockerized GraphDB Free & Virtuoso Open-Source
docker compose -f benchmarks/docker-head-to-head/docker-compose.yml up -d

# 2. Build SROIQ release binary
cargo build --release -p sroiq-bench --bin time-classify

# 3. Run full head-to-head harness
python3 benchmarks/docker-head-to-head/run_head_to_head.py \
  --output corpus/benchmarks/head-to-head-report.md

# 4. Tear down containers
docker compose -f benchmarks/docker-head-to-head/docker-compose.yml down -v
```
