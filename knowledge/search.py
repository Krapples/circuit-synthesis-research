"""Search the unified internal and external mathematics registry."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parent
INDEX = ROOT / "index.jsonl"
EVIDENCE_GRADES = (
    "conjectured",
    "computationally tested",
    "paper proved",
    "stubbed",
    "conditionally compiled",
    "verified",
    "integrated",
    "submitted",
    "accepted",
    "merged",
)


def flatten(value: Any) -> str:
    """Make nested registry metadata searchable without depending on key order."""
    if isinstance(value, dict):
        return " ".join(f"{key} {flatten(item)}" for key, item in sorted(value.items()))
    if isinstance(value, (list, tuple)):
        return " ".join(flatten(item) for item in value)
    if value is None:
        return ""
    return str(value)


def display_path(record: dict[str, Any]) -> str:
    path = str(record.get("path", ""))
    if record.get("record_type") == "internal":
        return path
    return (Path("knowledge") / path).as_posix()


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Search exact internal claims and source-grounded external mathematics."
    )
    parser.add_argument("--type", choices=("internal", "external"), dest="record_type")
    parser.add_argument("--grade", choices=EVIDENCE_GRADES)
    parser.add_argument("--limit", type=int, default=30)
    parser.add_argument("terms", nargs="+")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")

    terms = [term.casefold() for term in args.terms if term.strip()]
    if not terms:
        parser.error("provide at least one non-empty search term")

    records = [
        json.loads(line)
        for line in INDEX.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    hits: list[tuple[int, str, dict[str, Any]]] = []
    for record in records:
        if args.record_type and record.get("record_type") != args.record_type:
            continue
        if args.grade and record.get("evidence_grade") != args.grade:
            continue
        haystack = flatten(record).casefold()
        score = sum(haystack.count(term) for term in terms)
        if score:
            hits.append((score, str(record.get("id", "")), record))

    for score, record_id, record in sorted(hits, key=lambda item: (-item[0], item[1]))[
        : args.limit
    ]:
        kind = record.get("record_type", "external")
        grade = record.get("evidence_grade") or record.get("status") or "ungraded"
        title = str(record.get("title", ""))
        print(f"{score}\t{kind}\t{grade}\t{record_id}\t{title}\t{display_path(record)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
