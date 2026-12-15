#!/usr/bin/env python3
"""Materialize external support checks for a complete Golden discovery report.

This is deliberately fixture-specific: the pinned Golden file has one logical
axiom per line, and parser IDs omit declarations. It is not an OFN parser.
Every support gets a satisfiable control and a denial expected inconsistent.
Use frontier-atlas with the generated challenges.tsv to run pinned engines.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re

GOLDEN_SHA256 = "e51486c9342377b478c2bf955a2ac554f3bf1169985b4881cd09a3fe9c6d97e0"
NAMESPACE = "urn:tessera:golden-closure:"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def materialize(base, overlay):
    if overlay is None:
        return base
    return base.rstrip()[:-1] + "\n" + overlay + "\n)\n"


def generate(source, report, output):
    source_bytes = source.read_bytes()
    if digest(source_bytes) != GOLDEN_SHA256:
        raise ValueError("source differs from the pinned single-line Golden fixture")
    report_bytes = report.read_bytes()
    data = json.loads(report_bytes)
    if not (
        data.get("schema_version") == 1
        and data.get("passes") is True
        and data.get("complete") is True
        and data.get("base_consistency") == "consistent"
        and data.get("provenance", {}).get("input_sha256") == GOLDEN_SHA256
    ):
        raise ValueError("requires a complete passing discovery over the pinned Golden source")

    lines = [line.strip() for line in source_bytes.decode().splitlines()]
    prefixes = [line for line in lines if line.startswith("Prefix(")]
    declarations = [line for line in lines if line.startswith("Declaration(")]
    axioms = [
        line for line in lines
        if line and not line.startswith(("#", "Prefix(", "Declaration(", "Ontology(", ")"))
    ]
    if len(axioms) != 99 or data["provenance"].get("source_axiom_count") != len(axioms):
        raise ValueError("Golden source axiom layout changed")
    classes = set()
    individuals = set()
    for declaration in declarations:
        match = re.fullmatch(r"Declaration\((Class|NamedIndividual)\(:(\w+)\)\)", declaration)
        if match:
            (classes if match[1] == "Class" else individuals).add(NAMESPACE + match[2])

    base = "\n".join(prefixes + ["Ontology("] + declarations + [")", ""])
    manifest = [
        "# Golden discovery: source-support controls and denials",
        "# base: vocabulary.ofn",
        "# base-sha256: " + digest(base.encode()),
        "# id\ttier\texpected\tfamily\tkind\tfeatures\toverlay\tmaterialized SHA256",
    ]

    def row(identifier, expected, kind, overlay):
        text = materialize(base, overlay)
        manifest.append("\t".join([
            identifier, "required", expected, "source-support", kind,
            "discovery,source-support,replay", "-" if overlay is None else overlay,
            digest(text.encode()),
        ]))

    row("vocabulary-base", "consistent", "base", None)
    closures = data.get("closures", [])
    if not closures or data.get("counts", {}).get("accepted") != len(closures):
        raise ValueError("missing or inconsistent accepted consequence count")
    mappings = []
    seen = set()
    for index, closure in enumerate(closures):
        if closure.get("support_replay") != "verified":
            raise ValueError("unverified support")
        support = closure.get("support_axiom_ids")
        if not isinstance(support, list) or any(
            type(axiom) is not int or not 0 <= axiom < len(axioms) for axiom in support
        ) or support != sorted(set(support)):
            raise ValueError("invalid source axiom IDs")
        query = closure["consequence"]
        if query.get("kind") == "subclass":
            if query.get("sub") not in classes or query.get("sup") not in classes:
                raise ValueError("subclass consequence outside original class vocabulary")
            denial = (
                "ClassAssertion(ObjectIntersectionOf(<" + query["sub"]
                + "> ObjectComplementOf(<" + query["sup"] + ">)) _:supportProbe)"
            )
        elif query.get("kind") == "instance":
            if query.get("individual") not in individuals or query.get("class") not in classes:
                raise ValueError("instance consequence outside original named vocabulary")
            denial = (
                "ClassAssertion(ObjectComplementOf(<" + query["class"] + ">) <"
                + query["individual"] + ">)"
            )
        else:
            raise ValueError("unsupported consequence kind")
        key = json.dumps(query, sort_keys=True)
        if key in seen:
            raise ValueError("duplicate consequence")
        seen.add(key)
        premises = " ".join(axioms[axiom] for axiom in support)
        prefix = f"support-{index:03d}"
        # Empty support still needs an overlay to identify this control row.
        control = premises or "SubClassOf(owl:Thing owl:Thing)"
        row(prefix + "-control", "consistent", "control", control)
        row(prefix + "-denial", "inconsistent", "closure", (premises + " " + denial).strip())
        mappings.append({"id": prefix, **closure})

    # Refuse reuse so a failed or stale run cannot leave a mixed evidence set.
    output.mkdir(parents=True, exist_ok=False)
    (output / "discovery-report.json").write_bytes(report_bytes)
    (output / "vocabulary.ofn").write_text(base)
    (output / "challenges.tsv").write_text("\n".join(manifest) + "\n")
    (output / "source-map.json").write_text(json.dumps({
        "golden_sha256": GOLDEN_SHA256,
        "discovery_report_sha256": digest(report_bytes),
        "logical_axioms_by_id": axioms,
        "supports": mappings,
        "scope": "External checks of selected supports; not an independent proof-calculus checker.",
    }, indent=2) + "\n")
    return len(closures)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    try:
        count = generate(args.source, args.report, args.output)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"support generation failed: {error}\n")
    print(f"Materialized {count} source supports: {count} controls, {count} denials, one vocabulary base")


if __name__ == "__main__":
    main()
