#!/usr/bin/env python3
"""Materialize independent Lens expression controls and source-support denials.

The source and held-out workload are pinned fixtures with one axiom per line;
this script is deliberately not an OFN parser. A complete CLI report supplies
proposed consequences and support IDs, never the fixed workload truth oracle.
Run frontier-atlas/reference engines over the generated challenges.tsv. These
are external semantic checks, not an independent proof-calculus checker.
"""

import argparse
import hashlib
import json
from pathlib import Path


SOURCE_SHA256 = "563e59bd23cc420887cdf4aef9e78793c86ed50d72c9c6b0564544fe73f4966a"
WORKLOAD_SHA256 = "3a845c4964b25990cacc1a543e9a910f03718c4a1e176d26cd4d26127958a34b"
NAMESPACE = "urn:sroiq:shared-witness-lens:"
CLASSES = {NAMESPACE + name for name in ("Alpha", "Beta", "X", "Y", "Signal", "Hyp", "Split")}
ROLES = {NAMESPACE + name for name in ("obs", "supports", "investigates")}
INDIVIDUALS = {NAMESPACE + name for name in ("alpha", "beta", "split")}
MAX_REPORT_BYTES = 64 * 1024 * 1024
MAX_EXPRESSION_NODES = 128
MAX_EXPRESSION_DEPTH = 16


def digest(data):
    return hashlib.sha256(data).hexdigest()


def object_fields(value, fields):
    if not isinstance(value, dict) or set(value) != set(fields):
        raise ValueError("unexpected structured expression/query fields")


def quoted_iri(value, vocabulary):
    if not isinstance(value, str) or any(
        character.isspace() or ord(character) < 32 or ord(character) == 127
        or character in '<>"{}|^`\\' for character in value
    ):
        raise ValueError("unsafe IRI in expression report")
    if value not in vocabulary:
        raise ValueError("IRI outside the pinned original source vocabulary")
    return "<" + value + ">"


def role_ofn(role):
    if not isinstance(role, dict):
        raise ValueError("role must be a structured object")
    kind = role.get("kind")
    if kind in ("named", "inverse"):
        object_fields(role, ("kind", "iri"))
        name = quoted_iri(role["iri"], ROLES)
        return name if kind == "named" else "ObjectInverseOf(" + name + ")"
    if kind == "top":
        object_fields(role, ("kind",))
        return "<http://www.w3.org/2002/07/owl#topObjectProperty>"
    raise ValueError("unsupported role constructor")


def concept_ofn(expression):
    visited = 0

    def visit(value, depth):
        nonlocal visited
        visited += 1
        if visited > MAX_EXPRESSION_NODES or depth > MAX_EXPRESSION_DEPTH:
            raise ValueError("structured expression exceeds materializer bounds")
        if not isinstance(value, dict):
            raise ValueError("expression must be a structured object")
        kind = value.get("kind")
        if kind == "named":
            object_fields(value, ("kind", "iri"))
            return quoted_iri(value["iri"], CLASSES)
        if kind in ("top", "bottom"):
            object_fields(value, ("kind",))
            return "<http://www.w3.org/2002/07/owl#" + ("Thing" if kind == "top" else "Nothing") + ">"
        if kind == "not":
            object_fields(value, ("kind", "operand"))
            return "ObjectComplementOf(" + visit(value["operand"], depth + 1) + ")"
        if kind in ("and", "or"):
            object_fields(value, ("kind", "operands"))
            operands = value["operands"]
            if not isinstance(operands, list) or not 2 <= len(operands) <= 32:
                raise ValueError("invalid Boolean operand list")
            parts = sorted(visit(operand, depth + 1) for operand in operands)
            if len(set(parts)) != len(parts):
                raise ValueError("duplicate Boolean operands")
            constructor = "ObjectIntersectionOf" if kind == "and" else "ObjectUnionOf"
            return constructor + "(" + " ".join(parts) + ")"
        if kind in ("exists", "forall"):
            object_fields(value, ("kind", "role", "filler"))
            constructor = "ObjectSomeValuesFrom" if kind == "exists" else "ObjectAllValuesFrom"
            return constructor + "(" + role_ofn(value["role"]) + " " + visit(value["filler"], depth + 1) + ")"
        raise ValueError("unsupported expression constructor")

    return visit(expression, 0)


def query_denial(query):
    if not isinstance(query, dict):
        raise ValueError("query must be a structured object")
    if query.get("kind") == "subclass":
        object_fields(query, ("kind", "sub", "sup"))
        sub = concept_ofn(query["sub"])
        sup = concept_ofn(query["sup"])
        key = ("subclass", sub, sup)
        denial = "ClassAssertion(ObjectIntersectionOf(" + sub + " ObjectComplementOf(" + sup + ")) _:supportProbe)"
    elif query.get("kind") == "instance":
        object_fields(query, ("kind", "individual", "class"))
        individual = quoted_iri(query["individual"], INDIVIDUALS)
        expression = concept_ofn(query["class"])
        key = ("instance", individual, expression)
        denial = "ClassAssertion(ObjectComplementOf(" + expression + ") " + individual + ")"
    else:
        raise ValueError("unsupported consequence kind")
    return key, denial


def fixed_queries():
    """Seven independent oracle rows, matching the separately pinned workload."""
    def named(name):
        return {"kind": "named", "iri": NAMESPACE + name}

    def exists(role, filler):
        return {"kind": "exists", "role": named(role), "filler": filler}

    lens = exists("obs", {"kind": "and", "operands": [
        named("Signal"), exists("supports", named("Hyp")),
    ]})
    return [
        ("alpha-subclass", True, {"kind": "subclass", "sub": named("Alpha"), "sup": lens}),
        ("beta-subclass", True, {"kind": "subclass", "sub": named("Beta"), "sup": lens}),
        ("alpha-instance", True, {"kind": "instance", "individual": NAMESPACE + "alpha", "class": lens}),
        ("beta-instance", True, {"kind": "instance", "individual": NAMESPACE + "beta", "class": lens}),
        ("split-subclass", False, {"kind": "subclass", "sub": named("Split"), "sup": lens}),
        ("split-instance", False, {"kind": "instance", "individual": NAMESPACE + "split", "class": lens}),
        ("chain-consequence", True, {"kind": "subclass", "sub": lens, "sup": exists("investigates", named("Hyp"))}),
    ]


def materialize(base, overlay):
    if overlay is None:
        return base
    return base.rstrip()[:-1] + "\n" + overlay + "\n)\n"


def source_layout(source_bytes):
    if digest(source_bytes) != SOURCE_SHA256:
        raise ValueError("source differs from the pinned single-line Lens fixture")
    lines = [line.strip() for line in source_bytes.decode().splitlines()]
    prefixes = [line for line in lines if line.startswith("Prefix(")]
    axioms = [line for line in lines if line and not line.startswith(("Prefix(", "Ontology(", ")"))]
    if len(axioms) != 12:
        raise ValueError("Lens source axiom layout changed")
    declarations = []
    for kind, vocabulary in (("Class", CLASSES), ("ObjectProperty", ROLES), ("NamedIndividual", INDIVIDUALS)):
        declarations.extend("Declaration(" + kind + "(" + quoted_iri(iri, vocabulary) + "))" for iri in sorted(vocabulary))
    base = "\n".join(prefixes + ["Ontology("] + declarations + [")", ""])
    return axioms, base


def validate_report(data):
    if not isinstance(data, dict):
        raise ValueError("report must be an object")
    provenance = data.get("provenance", {})
    counts = data.get("counts", {})
    naming = data.get("naming", {})
    if not all(isinstance(value, dict) for value in (provenance, counts, naming)):
        raise ValueError("invalid report metadata")
    if not (
        type(data.get("schema_version")) is int and data["schema_version"] == 1
        and data.get("scope") == "bounded-object-expression-consequences"
        and data.get("status") == "complete"
        and data.get("passes") is True and data.get("complete") is True
        and data.get("base_checked") is True and data.get("base_consistency") == "consistent"
        and data.get("fatal_unresolved") is False and data.get("incomplete_reasons") == []
        and provenance.get("input_sha256") == SOURCE_SHA256
        and provenance.get("workload_sha256") == WORKLOAD_SHA256
        and type(provenance.get("source_axiom_count")) is int and provenance["source_axiom_count"] == 12
        and type(data.get("workload_query_count")) is int and data["workload_query_count"] == 7
        and naming.get("complete") is True
    ):
        raise ValueError("requires a complete passing expression report over the pinned Lens source and workload")
    for field in ("unknown_candidates", "unknown_antecedents", "missing_proofs", "replay_failures"):
        if type(counts.get(field)) is not int or counts[field] != 0:
            raise ValueError("report has unresolved evidence or missing counters")
    if type(naming.get("unknown_checks")) is not int or naming["unknown_checks"] != 0:
        raise ValueError("report has unresolved naming checks")
    closures = data.get("closures")
    if not isinstance(closures, list) or not closures:
        raise ValueError("report has no accepted expression consequences")
    if type(counts.get("accepted")) is not int or counts["accepted"] != len(closures):
        raise ValueError("accepted consequence count does not match closures")
    return closures


def generate(source, workload, report, output):
    source_bytes = source.read_bytes()
    axioms, base = source_layout(source_bytes)
    workload_bytes = workload.read_bytes()
    if digest(workload_bytes) != WORKLOAD_SHA256:
        raise ValueError("workload differs from the pinned seven-query Lens workload")
    with report.open("rb") as handle:
        report_bytes = handle.read(MAX_REPORT_BYTES + 1)
    if len(report_bytes) > MAX_REPORT_BYTES:
        raise ValueError("report exceeds materializer input bound")
    data = json.loads(report_bytes)
    closures = validate_report(data)
    manifest = [
        "# Lens expression discovery: source supports and independently fixed workload",
        "# base: vocabulary.ofn",
        "# base-sha256: " + digest(base.encode()),
        "# id\ttier\texpected\tfamily\tkind\tfeatures\toverlay\tmaterialized SHA256",
    ]

    def row(identifier, expected, family, kind, overlay):
        text = materialize(base, overlay)
        manifest.append("\t".join([
            identifier, "required", expected, family, kind,
            "expression-discovery,shared-witness,source-support,replay",
            "-" if overlay is None else overlay, digest(text.encode()),
        ]))

    row("vocabulary-base", "consistent", "source-vocabulary", "base", None)
    mappings = []
    seen = set()
    for index, closure in enumerate(closures):
        if not isinstance(closure, dict) or closure.get("support_replay") != "verified":
            raise ValueError("unverified source support")
        object_fields(closure, ("consequence", "support_axiom_ids", "support_replay"))
        support = closure.get("support_axiom_ids")
        if not isinstance(support, list) or not support or any(
            type(axiom) is not int or not 0 <= axiom < len(axioms) for axiom in support
        ) or support != sorted(set(support)):
            raise ValueError("invalid original source axiom IDs")
        query = closure.get("consequence")
        key, denial = query_denial(query)
        if key in seen:
            raise ValueError("duplicate expression consequence")
        seen.add(key)
        premises = " ".join(axioms[axiom] for axiom in support)
        prefix = f"support-{index:04d}"
        row(prefix + "-control", "consistent", "source-support", "control", premises)
        row(prefix + "-denial", "inconsistent", "source-support", "closure", premises + " " + denial)
        mappings.append({"id": prefix, **closure})

    fixed = []
    full_source = " ".join(axioms)
    for index, (name, entailed, query) in enumerate(fixed_queries()):
        _, denial = query_denial(query)
        prefix = f"heldout-{index:02d}-{name}"
        row(prefix + "-control", "consistent", "fixed-heldout-query", "control", full_source)
        row(prefix + "-denial", "inconsistent" if entailed else "consistent", "fixed-heldout-query",
            "closure" if entailed else "control", full_source + " " + denial)
        fixed.append({"id": prefix, "workload_index": index, "entailed": entailed,
                      "consequence": query, "expectation_source": "fixed independent Lens oracle"})

    # All validation precedes directory creation; refuse stale/mixed evidence.
    output.mkdir(parents=True, exist_ok=False)
    (output / "discovery-report.json").write_bytes(report_bytes)
    (output / "source.ofn").write_bytes(source_bytes)
    (output / "workload.ofn").write_bytes(workload_bytes)
    (output / "vocabulary.ofn").write_text(base)
    (output / "challenges.tsv").write_text("\n".join(manifest) + "\n")
    (output / "source-map.json").write_text(json.dumps({
        "schema_version": 1,
        "source_sha256": SOURCE_SHA256,
        "workload_sha256": WORKLOAD_SHA256,
        "discovery_report_sha256": digest(report_bytes),
        "logical_axioms_by_id": axioms,
        "supports": mappings,
        "fixed_heldout_queries": fixed,
        "row_count": 1 + 2 * len(closures) + 2 * len(fixed),
        "scope": "External semantic checks of selected source supports and seven independently fixed queries; not an independent proof-calculus checker.",
        "definitions_loaded": False,
    }, indent=2) + "\n")
    return len(closures), len(fixed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--workload", type=Path, help="defaults to workload.ofn next to the pinned source")
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    workload = args.workload or args.source.with_name("workload.ofn")
    try:
        count, fixed = generate(args.source, workload, args.report, args.output)
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as error:
        parser.exit(1, f"expression support generation failed: {error}\n")
    print(f"Materialized {count} source-support pairs, {fixed} fixed held-out query pairs, and one vocabulary base")


if __name__ == "__main__":
    main()
