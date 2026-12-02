"""Validate the unified mathematics registry and its linked evidence."""

from __future__ import annotations

import json
import re
from collections import Counter
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parent
REPO_ROOT = ROOT.parent
EVIDENCE_GRADES = {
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
}
INTERNAL_REQUIRED = {
    "id",
    "title",
    "statement",
    "model",
    "assumptions",
    "limit",
    "evidence_grade",
    "path",
    "terms",
    "source_ids",
    "related_ids",
    "implementation_paths",
    "lean_artifacts",
    "evidence_artifacts",
    "evidence_basis",
}


def read_jsonl(path: Path) -> list[dict[str, Any]]:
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


def duplicate_ids(rows: list[dict[str, Any]]) -> list[str]:
    return sorted(key for key, count in Counter(row.get("id") for row in rows).items() if count > 1)


def repo_path(relative: Any, *, base: Path, label: str, problems: list[str]) -> Path | None:
    if not isinstance(relative, str) or not relative.strip():
        problems.append(f"{label}: expected a non-empty relative path")
        return None
    candidate = (base / Path(relative.replace("\\", "/"))).resolve()
    try:
        candidate.relative_to(REPO_ROOT.resolve())
    except ValueError:
        problems.append(f"{label}: path escapes repository: {relative}")
        return None
    if not candidate.is_file():
        problems.append(f"{label}: missing file {relative}")
        return None
    return candidate


def validate_internal(record: dict[str, Any], problems: list[str]) -> None:
    missing = sorted(INTERNAL_REQUIRED - record.keys())
    if missing:
        problems.append(f"internal {record.get('id')}: missing fields {', '.join(missing)}")
    for key in ("statement", "model", "assumptions", "limit", "evidence_basis"):
        if not isinstance(record.get(key), str) or not record[key].strip():
            problems.append(f"internal {record.get('id')}: {key} must be non-empty text")

    grade = record.get("evidence_grade")
    if grade not in EVIDENCE_GRADES:
        problems.append(f"internal {record.get('id')}: unknown AGENTS evidence grade {grade!r}")

    if not isinstance(record.get("terms"), list) or not record.get("terms"):
        problems.append(f"internal {record.get('id')}: terms must be a non-empty list")
    for key in ("source_ids", "related_ids", "implementation_paths", "lean_artifacts", "evidence_artifacts"):
        if not isinstance(record.get(key), list):
            problems.append(f"internal {record.get('id')}: {key} must be a list")

    repo_path(record.get("path"), base=REPO_ROOT, label=f"internal {record.get('id')} primary note", problems=problems)
    for path in record.get("implementation_paths", []) if isinstance(record.get("implementation_paths"), list) else []:
        repo_path(path, base=REPO_ROOT, label=f"internal {record.get('id')} implementation", problems=problems)

    lean_artifacts = record.get("lean_artifacts", [])
    if not isinstance(lean_artifacts, list):
        lean_artifacts = []
    for artifact in lean_artifacts:
        if not isinstance(artifact, dict):
            problems.append(f"internal {record.get('id')}: Lean artifacts must be objects")
            continue
        lean_file = repo_path(
            artifact.get("path"),
            base=REPO_ROOT,
            label=f"internal {record.get('id')} Lean artifact",
            problems=problems,
        )
        declarations = artifact.get("declarations", [])
        if not isinstance(declarations, list):
            problems.append(f"internal {record.get('id')}: Lean declarations must be a list")
            continue
        if lean_file:
            source = lean_file.read_text(encoding="utf-8-sig")
            for declaration in declarations:
                # Lean permits trailing primes in theorem names (for example `f'`).
                # Use a negative identifier continuation check instead of `\b`, which
                # cannot terminate after a prime because prime is not a word character.
                pattern = rf"\b(?:theorem|lemma|def)\s+{re.escape(str(declaration))}(?![\w'])"
                if not re.search(pattern, source):
                    problems.append(
                        f"internal {record.get('id')}: Lean declaration {declaration!r} "
                        f"not found in {artifact.get('path')}"
                    )

    for artifact in record.get("evidence_artifacts", []) if isinstance(record.get("evidence_artifacts"), list) else []:
        if not isinstance(artifact, dict):
            problems.append(f"internal {record.get('id')}: evidence artifacts must be objects")
            continue
        repo_path(
            artifact.get("path"),
            base=REPO_ROOT,
            label=f"internal {record.get('id')} evidence artifact",
            problems=problems,
        )


def main() -> int:
    bibliography = read_jsonl(ROOT / "bibliography.jsonl")
    index = read_jsonl(ROOT / "index.jsonl")
    queue = json.loads((ROOT / "research_queue.json").read_text(encoding="utf-8-sig"))
    problems: list[str] = []

    for label, rows in (("bibliography", bibliography), ("index", index), ("queue", queue["entries"])):
        duplicates = duplicate_ids(rows)
        if duplicates:
            problems.append(f"{label}: duplicate ids: {', '.join(duplicates)}")

    bibliography_ids = set()
    for record in bibliography:
        if record.get("id"):
            bibliography_ids.add(record["id"])
        bibliography_ids.update(record.get("aliases", []))

    index_ids = {record.get("id") for record in index if record.get("id")}
    internal_count = 0
    external_count = 0
    for record in index:
        record_id = record.get("id", "<missing-id>")
        record_type = record.get("record_type")
        if record_type == "internal":
            internal_count += 1
            validate_internal(record, problems)
        elif record_type == "external":
            external_count += 1
            target = repo_path(
                record.get("path"),
                base=ROOT,
                label=f"external {record_id} note",
                problems=problems,
            )
            if not record.get("status"):
                problems.append(f"external {record_id}: missing preserved source/review status")
        else:
            problems.append(f"index {record_id}: record_type must be 'internal' or 'external'")

        for source_id in record.get("source_ids", []):
            if source_id not in bibliography_ids:
                problems.append(f"index {record_id}: missing bibliography source {source_id}")
        for related_id in record.get("related_ids", []):
            if related_id not in index_ids:
                problems.append(f"index {record_id}: missing related registry entry {related_id}")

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
            continue  # active source batches are integrated after their queue item completes
        for line_no, record in enumerate(read_jsonl(manifest), 1):
            source_id = record.get("id") or record.get("key") or record.get("stable_id") or record.get("source_id")
            if not source_id:
                problems.append(f"{manifest.relative_to(ROOT)}:{line_no}: missing id/key")
            elif source_id not in bibliography_ids:
                problems.append(
                    f"{manifest.relative_to(ROOT)}:{line_no}: source {source_id} "
                    "is absent from bibliography ids/aliases"
                )

    if problems:
        print("Mathematics registry validation failed:")
        for problem in problems:
            print(f"- {problem}")
        return 1

    print(
        f"OK: {external_count} external literature entries; {internal_count} internal claims; "
        f"{len(bibliography)} bibliography records; {len(queue['entries'])} queue items; "
        "all source IDs, claim links, proof names and artifact paths resolve."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
