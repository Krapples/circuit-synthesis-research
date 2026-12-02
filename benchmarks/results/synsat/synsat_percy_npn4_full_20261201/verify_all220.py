#!/usr/bin/env python3
"""Independently audit the complete Percy/SynSat NPN4 result file."""
from __future__ import annotations

from collections import Counter
import hashlib
import argparse
import json
from pathlib import Path
import statistics
import sys

RESULTS = Path(__file__).resolve().parent
ROOT = RESULTS.parents[3]
sys.path.insert(0, str(ROOT / "sat-search" / "baselines"))
import run_baselines as baselines  # noqa: E402


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--prefix", default="all220",
                    help="result filename prefix, e.g. all220-auto-cubes")
    ap.add_argument("--log-dir", type=Path,
                    help="solver log directory; defaults to this packet's logs/<prefix>")
    args = ap.parse_args()
    run_path = RESULTS / f"{args.prefix}.jsonl"
    manifest_path = RESULTS / f"{args.prefix}.manifest.json"
    rows = [json.loads(line) for line in run_path.read_text(encoding="utf-8").splitlines()
            if line.strip()]
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    representatives = baselines.npn4_classes()
    expected: dict[str, tuple[int, int]] = {}
    for truth in representatives:
        support, _, _ = baselines.essential_restrict(4, truth, 0xFFFF)
        if support > 1:
            expected[f"npn4-{truth:04x}"] = (truth, support)

    seen = Counter(row.get("target", {}).get("name") for row in rows)
    actual_names = set(seen)
    failures: list[dict] = []
    run_errors = [{"name": row.get("target", {}).get("name"), "error": row["error"]}
                  for row in rows if row.get("error")]
    if run_errors:
        failures.append({"check": "benchmark process errors", "errors": run_errors})
    if len(representatives) != 222:
        failures.append({"check": "NPN orbit count", "observed": len(representatives), "expected": 222})
    if len(expected) != 220:
        failures.append({"check": "nontrivial class count", "observed": len(expected), "expected": 220})
    if len(rows) != 220 or actual_names != set(expected) or any(n != 1 for n in seen.values()):
        failures.append({"check": "result coverage", "rows": len(rows),
                         "unique_names": len(actual_names), "missing": sorted(set(expected) - actual_names),
                         "extra": sorted(actual_names - set(expected)),
                         "duplicates": sorted(name for name, count in seen.items() if count != 1)})

    manifest_targets = manifest.get("targets", [])
    canonical_payload = [
        {"name": target["name"], "n": target["n"], "tt": target["tt"]}
        for target in sorted(manifest_targets, key=lambda target: target["name"])
    ]
    target_digest = hashlib.sha256(json.dumps(
        canonical_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    if target_digest != manifest.get("target_set_sha256"):
        failures.append({"check": "manifest target hash", "observed": target_digest,
                         "expected": manifest.get("target_set_sha256")})

    tool_statuses = {tool: Counter() for tool in ("percy", "synsat")}
    verified = Counter()
    size_disagreements: list[dict] = []
    jointly_solved: list[dict] = []
    for row in rows:
        target = row.get("target", {})
        name = target.get("name")
        if name in expected:
            truth, support = expected[name]
            if (target.get("n") != 4 or int(target.get("tt", "0"), 16) != truth
                    or target.get("essential_inputs") != support):
                failures.append({"check": "target definition", "name": name,
                                 "observed": target, "expected_truth": f"{truth:04x}",
                                 "expected_support": support})

        for tool in ("percy", "synsat"):
            arm = row.get(tool) or {}
            final = arm.get("final") or {}
            status = final.get("final", "PROCESS_ERROR")
            tool_statuses[tool][status] += 1
            if status != "SAT":
                continue
            try:
                if tool == "percy":
                    if final.get("aig") is not True:
                        raise ValueError("Percy result is not marked AIG")
                    raw_out = final["out"]
                    if len(raw_out) != 2 or int(raw_out[0]) < 1:
                        raise ValueError("Percy output wire is not a 1-based circuit node")
                    gates = [[int(op), int(a), int(b)] for op, a, b in final["chain"]]
                    output = [int(raw_out[0]) - 1, int(raw_out[1])]
                else:
                    gates = [[int(op), int(a), int(b)] for op, a, b in final["gates"]]
                    output = [int(final["out"][0]), int(final["out"][1])]
                if len(gates) != int(final["steps"]):
                    raise ValueError(f"gate list length {len(gates)} != reported steps {final['steps']}")
                if not baselines.verify(4, int(target["tt"], 16), 0xFFFF, gates, output):
                    raise ValueError("independent full truth-table/AIG check failed")
                verified[tool] += 1
            except Exception as exc:  # retain the first concrete failure per row/tool
                failures.append({"check": "independent circuit verification", "name": name,
                                 "tool": tool, "error": f"{type(exc).__name__}: {exc}"})

        percy = (row.get("percy") or {}).get("final") or {}
        synsat = (row.get("synsat") or {}).get("final") or {}
        if percy.get("final") == "SAT" and synsat.get("final") == "SAT":
            jointly_solved.append(row)
            if percy.get("steps") != synsat.get("steps"):
                size_disagreements.append({"name": name, "percy": percy.get("steps"),
                                           "synsat": synsat.get("steps")})

    pair_counts = Counter()
    for row in rows:
        p_sat = ((row.get("percy") or {}).get("final") or {}).get("final") == "SAT"
        s_sat = ((row.get("synsat") or {}).get("final") or {}).get("final") == "SAT"
        pair_counts[("both" if p_sat and s_sat else "percy-only" if p_sat
                     else "synsat-only" if s_sat else "neither")] += 1

    # The manifest preserves the original runner path as provenance. Resolve logs
    # from the packet itself so migrated evidence remains independently auditable.
    log_dir = args.log_dir or (RESULTS / "logs" / args.prefix)
    log_count = sum(1 for path in log_dir.rglob("*.log") if path.is_file())
    if log_count != 440:
        failures.append({"check": "full solver logs", "observed": log_count, "expected": 440})
    if size_disagreements:
        failures.append({"check": "jointly solved gate counts", "disagreements": size_disagreements})

    ratios = [row["synsat"]["process_seconds"] / row["percy"]["process_seconds"]
              for row in jointly_solved if row["percy"].get("process_seconds", 0) > 0]
    audit = {
        "schema": "independent-npn4-circuit-audit/1",
        "target_universe": "220 nontrivial four-input NPN classes (222 orbits, support 0/1 excluded)",
        "targets": {"rows": len(rows), "unique_names": len(actual_names),
                    "expected_classes": len(expected), "manifest_hash_matches": target_digest == manifest.get("target_set_sha256")},
        "solver_statuses": {tool: dict(sorted(counts.items())) for tool, counts in tool_statuses.items()},
        "independently_verified_witnesses": dict(verified),
        "paired_outcomes": {name: pair_counts[name] for name in ("both", "percy-only", "synsat-only", "neither")},
        "joint_size_disagreements": size_disagreements,
        "jointly_solved_median_process_seconds": {
            "percy": round(statistics.median(row["percy"]["process_seconds"] for row in jointly_solved), 6),
            "synsat": round(statistics.median(row["synsat"]["process_seconds"] for row in jointly_solved), 6),
            "median_synsat_over_percy_ratio": round(statistics.median(ratios), 6),
            "synsat_faster_target_pairs": sum(ratio < 1 for ratio in ratios),
        },
        "solver_log_files": log_count,
        "failures": failures,
        "valid": not failures and verified == Counter({"percy": tool_statuses["percy"]["SAT"],
                                                        "synsat": tool_statuses["synsat"]["SAT"]}),
        "evidence_grade": "computationally tested; witnesses independently checked; no formal proof artifacts retained",
    }
    audit_path = RESULTS / f"{args.prefix}-independent-verification.json"
    audit_path.write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"valid": audit["valid"], "audit": str(audit_path),
                      "failures": len(failures), "verified": dict(verified)}, indent=2))
    return 0 if audit["valid"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
