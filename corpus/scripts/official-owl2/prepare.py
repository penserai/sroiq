#!/usr/bin/env python3
"""Pin and extract the original approved W3C OWL 2 semantic test documents."""
import argparse
import hashlib
import json
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

URL = "https://www.w3.org/2009/11/owl-test/approved/all.rdf"
ARCHIVE_SHA256 = "6236dab71c2264903131042808e79e4aa41afab528f7cf6e633d2e3926b89b04"
NS = {"t": "http://www.w3.org/2007/OWL/testOntology#", "r": "http://www.w3.org/1999/02/22-rdf-syntax-ns#"}
RESOURCE = "{" + NS["r"] + "}resource"
ABOUT = "{" + NS["r"] + "}about"
TYPES = {
    "ConsistencyTest": ("CONSISTENCY", "consistent"),
    "InconsistencyTest": ("INCONSISTENCY", "inconsistent"),
    "PositiveEntailmentTest": ("POSITIVE_ENTAILMENT", "entailed"),
    "NegativeEntailmentTest": ("NEGATIVE_ENTAILMENT", "not_entailed"),
}
FORMATS = [("fs", "FUNCTIONAL", "ofn"), ("rdfXml", "RDFXML", "rdf"), ("owlXml", "OWLXML", "owx")]
IMPORT_FORMATS = [("fsInputOntology", "FUNCTIONAL", "ofn"),
                  ("rdfXmlInputOntology", "RDFXML", "rdf"),
                  ("owlXmlInputOntology", "OWLXML", "owx")]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def resources(case, key):
    values = [element.get(RESOURCE) for element in case.findall(key, NS)]
    require(all(isinstance(value, str) for value in values), "metadata resource lacks an IRI")
    return sorted(set(values))


def short(case, key):
    return {value.rsplit("#", 1)[-1] for value in resources(case, key)}


def anonymous_conclusion(text, syntax):
    """Conservative guard; joined existential conclusion witnesses need another adapter."""
    if syntax == "FUNCTIONAL":
        return "_:" in text
    try:
        root = ET.fromstring(text)
    except ET.ParseError:
        return False  # the parser must report malformed input, not skip it
    rdf = "{" + NS["r"] + "}"
    owl = "{http://www.w3.org/2002/07/owl#}"
    structural = {owl + "Class", owl + "Restriction", owl + "DataRange", "{http://www.w3.org/2000/01/rdf-schema#}Datatype"}

    def guarded(node, top=False):
        if top and node.tag == owl + "Ontology":
            return False
        if rdf + "nodeID" in node.attrib:
            return True
        identified = rdf + "about" in node.attrib or rdf + "ID" in node.attrib
        if not identified and (top or node.tag not in structural):
            return True
        for prop in node:
            if prop.get(rdf + "parseType") == "Literal":
                continue
            if prop.get(rdf + "parseType") == "Resource":
                return True
            if any(guarded(child) for child in prop):
                return True
        return False

    return any(guarded(node, True) for node in root)


def imported_documents(raw):
    """Extract the archive's embedded ontology documents by their exact IRI.

    The approved W3C manifest stores imported ontologies as ``owl:Thing``
    records.  The record IRI is only a catalogue key; the
    ``t:importedOntologyIRI`` resource is the IRI that appears in an
    ``owl:imports`` declaration.  Keep the original bytes and authenticate
    duplicate records so an offline resolver cannot silently choose a
    different document.
    """
    root = ET.fromstring(raw)
    documents = {}
    for record in root:
        iri_values = resources(record, "t:importedOntologyIRI")
        if not iri_values:
            continue
        choices = []
        for prop, syntax, extension in IMPORT_FORMATS:
            for element in record.findall("t:" + prop, NS):
                text = element.text or ""
                choices.append({"property": NS["t"] + prop, "syntax": syntax,
                                "extension": extension, "sha256": sha(text.encode("utf-8")),
                                "text": text})
        require(choices, "import record has no embedded ontology document")
        # Prefer the same serialization policy as test inputs while retaining
        # every byte exactly as published in the manifest.
        choices.sort(key=lambda value: next(index for index, item in enumerate(IMPORT_FORMATS)
                                            if item[0] in value["property"]))
        document = choices[0]
        for iri in iri_values:
            existing = documents.get(iri)
            if existing is not None:
                require(existing["sha256"] == document["sha256"] and
                        existing["text"] == document["text"],
                        "conflicting embedded documents for imported ontology " + iri)
            else:
                documents[iri] = {**document, "iri": iri,
                                  "source_record": record.get(ABOUT)}
    return {iri: documents[iri] for iri in sorted(documents)}


def offline_import_map(raw, root):
    """Return authenticated map metadata with paths rooted at ``root``."""
    documents = imported_documents(raw)
    return {
        iri: {"iri": iri, "path": str(root / "imports" /
                                      (document["sha256"] + "." + document["extension"])),
              "sha256": document["sha256"], "extension": document["extension"],
              "syntax": document["syntax"], "source_record": document["source_record"]}
        for iri, document in documents.items()
    }


def describe_archive(raw):
    """Pure extraction; the runner re-derives expectations from the pinned archive."""
    require(sha(raw) == ARCHIVE_SHA256, "approved archive SHA256 mismatch")
    cases = ET.fromstring(raw).findall("t:TestCase", NS)
    require(len(cases) == 355, "approved record count changed")
    records, jobs, documents, seen = [], [], {}, set()
    for case in cases:
        iri = case.get(ABOUT)
        identifier = case.findtext("t:identifier", namespaces=NS)
        require(iri and identifier and iri not in seen, "missing or duplicate test identity")
        seen.add(iri)
        meta = {"test_iri": iri, "identifier": identifier,
                "status": resources(case, "t:status"), "semantics": resources(case, "t:semantics"),
                "species": resources(case, "t:species"), "types": resources(case, "r:type"),
                "normative_syntax": resources(case, "t:normativeSyntax")}
        selected = (short(case, "t:status") == {"Approved"} and "DIRECT" in short(case, "t:semantics")
                    and "DL" in short(case, "t:species"))
        meta["selected"] = selected
        records.append(meta)
        if not selected:
            continue
        record_id = sha(iri.encode("utf-8"))[:16]
        docs = {}
        for element in case:
            prop = element.tag.split("}", 1)[1]
            for prefix, syntax, extension in FORMATS:
                if prop.startswith(prefix) and prop.endswith("Ontology"):
                    text = element.text or ""
                    value = {"property": NS["t"] + prop, "syntax": syntax, "extension": extension,
                             "sha256": sha(text.encode("utf-8")), "text": text}
                    require(prop not in docs or docs[prop] == value, "conflicting document literals")
                    docs[prop] = value
        require(record_id not in documents, "record ID collision")
        documents[record_id] = docs
        meta["record_id"] = record_id
        meta["manifest_imports"] = resources(case, "t:importedOntology")
        for official_type in sorted(short(case, "r:type") & TYPES.keys()):
            kind, expected = TYPES[official_type]
            suffix = "NonConclusionOntology" if kind == "NEGATIVE_ENTAILMENT" else "ConclusionOntology"
            needs_conclusion = kind.endswith("ENTAILMENT")
            choices = [prefix for prefix, _, _ in FORMATS if prefix + "PremiseOntology" in docs
                       and (not needs_conclusion or prefix + suffix in docs)]
            require(choices, f"no original complete serialization: {identifier}/{kind}")
            prefix = choices[0]
            premise = docs[prefix + "PremiseOntology"]
            conclusion = docs[prefix + suffix] if needs_conclusion else None
            jobs.append({"test_iri": iri, "identifier": identifier, "record_id": record_id,
                         "official_type": NS["t"] + official_type, "test_type": kind, "expected": expected,
                         "premise_property": prefix + "PremiseOntology", "premise_sha256": premise["sha256"],
                         "conclusion_property": prefix + suffix if conclusion else None,
                         "conclusion_sha256": conclusion["sha256"] if conclusion else None,
                         "extension": premise["extension"], "selected_syntax": premise["syntax"],
                         "manifest_imports": meta["manifest_imports"], "source_url": URL,
                         "archive_sha256": ARCHIVE_SHA256,
                         "conclusion_has_unhandled_anonymous_structure": anonymous_conclusion(conclusion["text"], conclusion["syntax"]) if conclusion else False})
    require(sum(record["selected"] for record in records) == 266 and len(jobs) == 350,
            "selected record or semantic obligation count changed")
    return records, jobs, documents


def paths_for(job, root):
    folder = root / "tasks" / (job["record_id"] + "-" + job["test_type"].lower())
    return {"job_path": str(folder / "job.json"), "premise_path": str(folder / ("premise." + job["extension"])),
            "conclusion_path": str(folder / ("conclusion." + job["extension"])) if job["conclusion_property"] else None,
            "import_map_path": str(root / "import-map.json")}


def materialize(raw, output):
    records, specs, documents = describe_archive(raw)
    output.mkdir(parents=True, exist_ok=False)
    root = output.resolve()
    (root / "approved-all.rdf").write_bytes(raw)
    import_documents = imported_documents(raw)
    import_map = offline_import_map(raw, root)
    (root / "imports").mkdir()
    for iri, document in import_documents.items():
        path = Path(import_map[iri]["path"])
        path.write_bytes(document["text"].encode("utf-8"))
    write_json(root / "import-map.json", {"archive_sha256": ARCHIVE_SHA256,
                                           "documents": import_map})
    for record_id, docs in documents.items():
        folder = root / "records" / record_id
        folder.mkdir(parents=True)
        for prop, doc in docs.items():
            (folder / (prop + "." + doc["extension"])).write_bytes(doc["text"].encode("utf-8"))
    jobs = []
    for spec in specs:
        job = {**spec, **paths_for(spec, root)}
        folder = Path(job["job_path"]).parent
        folder.mkdir(parents=True, exist_ok=False)
        docs = documents[job["record_id"]]
        for part in ["premise", "conclusion"]:
            if job[part + "_path"]:
                Path(job[part + "_path"]).write_bytes(docs[job[part + "_property"]]["text"].encode("utf-8"))
        (folder / "type.txt").write_text(job["test_type"] + "\n", encoding="utf-8")
        write_json(Path(job["job_path"]), job)
        jobs.append(job)
    manifest = {"source_url": URL, "archive_sha256": ARCHIVE_SHA256, "approved_records": 355,
                "selected_records": 266, "semantic_obligations": 350,
                "selection": "Approved AND DIRECT AND DL; every declared semantic test type",
                "syntax_policy": "original FUNCTIONAL if complete, otherwise RDFXML then OWLXML",
                "offline_imports": len(import_map),
                "offline_import_map": str(root / "import-map.json"),
                "all_approved_records": records, "jobs": jobs}
    write_json(root / "manifest.json", manifest)
    return manifest


def validated_jobs(root):
    """Authenticate metadata and worker jobs against original W3C declarations."""
    root = root.resolve(strict=True)
    records, specs, _ = describe_archive((root / "approved-all.rdf").read_bytes())
    expected_import_map = offline_import_map((root / "approved-all.rdf").read_bytes(), root)
    import_map = json.loads((root / "import-map.json").read_text(encoding="utf-8"))
    require(import_map == {"archive_sha256": ARCHIVE_SHA256, "documents": expected_import_map},
            "offline import map differs from the official archive")
    for document in expected_import_map.values():
        path = Path(document["path"])
        require(sha(path.read_bytes()) == document["sha256"], "offline import document changed")
    manifest = json.loads((root / "manifest.json").read_text(encoding="utf-8"))
    expected = [{**spec, **paths_for(spec, root)} for spec in specs]
    require(manifest["all_approved_records"] == records and manifest["jobs"] == expected,
            "manifest metadata differs from the official archive")
    require((manifest["approved_records"], manifest["selected_records"], manifest["semantic_obligations"]) == (355, 266, 350),
            "manifest coverage counts differ")
    require(manifest["offline_imports"] == len(expected_import_map)
            and manifest["offline_import_map"] == str(root / "import-map.json"),
            "manifest offline import metadata differs")
    for job in expected:
        require(json.loads(Path(job["job_path"]).read_text(encoding="utf-8")) == job, "worker job metadata changed")
        require((Path(job["job_path"]).parent / "type.txt").read_text(encoding="utf-8") == job["test_type"] + "\n", "worker test type changed")
        for part in ["premise", "conclusion"]:
            if job[part + "_path"]:
                require(sha(Path(job[part + "_path"]).read_bytes()) == job[part + "_sha256"], "original input changed")
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="local original approved/all.rdf; otherwise fetch pinned W3C URL")
    parser.add_argument("--output", type=Path, required=True, help="new output directory")
    args = parser.parse_args()
    raw = args.archive.read_bytes() if args.archive else urllib.request.urlopen(URL, timeout=60).read()
    manifest = materialize(raw, args.output)
    print(json.dumps({key: manifest[key] for key in ["archive_sha256", "approved_records", "selected_records", "semantic_obligations"]}, indent=2))


if __name__ == "__main__":
    main()
