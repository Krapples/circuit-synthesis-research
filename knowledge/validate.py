"""Validate the deterministic circuit-synthesis literature registries."""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def read_jsonl(path: Path) -> list[dict]:
    rows = []
    for line_no, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
        if not line.strip():
            continue
        try:
            value = json.loads(line)
        except json.JSONDecodeError as exc:
            raise ValueError(f"{path.name}:{line_no}: {exc}") from exc
        if not isinstance(value, dict):
            raise ValueError(f"{path.name}:{line_no}: expected a JSON object")
        rows.append(value)
    return rows


def duplicate_ids(rows: list[dict]) -> list[str]:
    return sorted(key for key, count in Counter(row.get("id") for row in rows).items() if count > 1)


def main() -> int:
    bibliography = read_jsonl(ROOT / "bibliography.jsonl")
    index = read_jsonl(ROOT / "index.jsonl")
    queue = json.loads((ROOT / "research_queue.json").read_text(encoding="utf-8-sig"))
    problems: list[str] = []

    for label, rows in (("bibliography", bibliography), ("index", index), ("queue", queue["entries"])):
        duplicates = duplicate_ids(rows)
        if duplicates:
            problems.append(f"{label}: duplicate ids: {', '.join(duplicates)}")

    source_ids = set()
    for record in bibliography:
        if record.get("id"):
            source_ids.add(record["id"])
        source_ids.update(record.get("aliases", []))

    for record in index:
        for source_id in record.get("source_ids", []):
            if source_id not in source_ids:
                problems.append(f"index {record.get('id')}: missing bibliography source {source_id}")
        target = ROOT / record.get("path", "")
        if not target.is_file():
            problems.append(f"index {record.get('id')}: missing note {record.get('path')}")

    active_artifacts = {
        str(entry.get("artifact", "")).replace("\\", "/")
        for entry in queue.get("entries", [])
        if entry.get("status") == "active"
    }
    active_manifests = {
        str(Path(artifact).with_suffix(".sources.jsonl")).replace("\\", "/")
        for artifact in active_artifacts
    }
    for manifest in sorted(ROOT.rglob("*.sources.jsonl")):
        if manifest.relative_to(ROOT).as_posix() in active_manifests:
            continue  # in-progress agent output is integrated after its queue item completes
        for line_no, record in enumerate(read_jsonl(manifest), 1):
            source_id = record.get("id") or record.get("key") or record.get("stable_id") or record.get("source_id")
            if not source_id:
                problems.append(f"{manifest.relative_to(ROOT)}:{line_no}: missing id/key")
            elif source_id not in source_ids:
                problems.append(
                    f"{manifest.relative_to(ROOT)}:{line_no}: source {source_id} "
                    "is absent from bibliography ids/aliases"
                )

    if problems:
        print("Knowledge base validation failed:")
        for problem in problems:
            print(f"- {problem}")
        return 1

    print(
        f"OK: {len(bibliography)} bibliography records; {len(index)} indexed entries; "
        f"{len(queue['entries'])} queue items; all source IDs and note paths resolve."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
