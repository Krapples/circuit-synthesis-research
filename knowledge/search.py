"""Deterministic retrieval over the compact local literature index."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
INDEX = ROOT / "index.jsonl"


def main():
    terms = [term.casefold() for term in sys.argv[1:] if term.strip()]
    if not terms:
        print("usage: python knowledge/search.py TERM [TERM ...]", file=sys.stderr)
        return 2
    records = [json.loads(line) for line in INDEX.read_text(encoding="utf-8").splitlines() if line.strip()]
    hits = []
    for record in records:
        haystack = " ".join(str(value) for value in record.values()).casefold()
        score = sum(haystack.count(term) for term in terms)
        if score:
            hits.append((score, record["id"], record))
    for score, _, record in sorted(hits, key=lambda item: (-item[0], item[1])):
        print(f"{score}\t{record['id']}\t{record['title']}\t{record['path']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
