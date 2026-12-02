#!/usr/bin/env python3
"""Reconstruct and independently certify NPN4 budgets absent from a bound run.

The script does not treat a missing solver call as an UNSAT result. It compares
the baseline and complexity-bound JSONL traces, generates a target-specific
mathematical lower-bound certificate, verifies it with synsat_math_check, and
labels each omitted baseline UNSAT budget as certified only when k < L.
This is an after-the-fact certificate; the old logs do not record which bound
caused a particular budget to be skipped.
"""
from __future__ import annotations

import argparse
import json
import subprocess
from pathlib import Path


def read_jsonl(path: Path) -> dict[str, dict]:
    rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip()]
    by_name = {row["target"]["name"]: row for row in rows}
    if len(by_name) != len(rows):
        raise ValueError(f"duplicate targets in {path}")
    return by_name


def run_json(command: list[str]) -> dict:
    proc = subprocess.run(command, text=True, capture_output=True, check=False)
    if proc.returncode:
        raise RuntimeError(f"command failed ({proc.returncode}): {command}\n{proc.stderr}")
    records = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith("{")]
    if not records:
        raise RuntimeError(f"no JSON output from {command}: {proc.stdout}\n{proc.stderr}")
    return records[-1]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--baseline", type=Path, required=True)
    ap.add_argument("--bounded", type=Path, required=True)
    ap.add_argument("--synsat", type=Path, required=True)
    ap.add_argument("--checker", type=Path, required=True)
    ap.add_argument("--outdir", type=Path, required=True)
    args = ap.parse_args()
    baseline, bounded = read_jsonl(args.baseline), read_jsonl(args.bounded)
    if baseline.keys() != bounded.keys():
        raise ValueError("baseline and bounded runs must cover identical target names")
    args.outdir.mkdir(parents=True, exist_ok=False)
    rows = []
    for name in sorted(baseline):
        base, bound = baseline[name], bounded[name]
        target = base["target"]
        if target != bound["target"]:
            raise ValueError(f"target metadata mismatch for {name}")
        base_calls = {int(b["k"]): b["status"] for b in base["synsat"]["budgets"]}
        bound_calls = {int(b["k"]): b["status"] for b in bound["synsat"]["budgets"]}
        missing = sorted(k for k, status in base_calls.items()
                         if status == "UNSAT" and k not in bound_calls)
        unexpected = sorted(k for k in missing if k >= min(bound_calls, default=10**9))
        if unexpected:
            raise ValueError(f"non-prefix omitted budgets for {name}: {unexpected}")
        tt = int(target["tt"], 16)
        stem = args.outdir / f"{tt:04x}"
        certificate = stem.with_suffix(".mathcert")
        cert_command = [str(args.synsat), "--n", str(target["n"]), "--tt", hex(tt),
                        "--start", "0", "--max", "0", "--bound-only",
                        "--complexity-bounds", "--math-certificate", str(certificate)]
        cert_result = run_json(cert_command)
        check_result = run_json([str(args.checker), str(certificate)])
        if check_result.get("verified") is not True or check_result.get("truth", "").lower() != f"{tt:x}":
            raise RuntimeError(f"independent certificate check failed for {name}: {check_result}")
        lower = int(check_result["lower_bound"])
        certified = [k for k in missing if k < lower]
        open_budgets = [k for k in missing if k >= lower]
        rows.append({"target": name, "truth_table": f"{tt:04x}",
                     "baseline_final": base["synsat"]["final"],
                     "bounded_final": bound["synsat"]["final"],
                     "omitted_baseline_unsat_budgets": missing,
                     "certificate_lower_bound": lower,
                     "certificate_file": certificate.name,
                     "certificate_sha256": __import__("hashlib").sha256(certificate.read_bytes()).hexdigest(),
                     "checker_result": check_result,
                     "reported_bound_only_lower_bound": cert_result["lower_bound"],
                     "certified_omissions": certified,
                     "open_omissions": open_budgets})
    output = {"schema": "synsat-skipped-budget-audit/1",
              "basis": "free-NOT two-input AND/OR AIG",
              "baseline": args.baseline.name, "bounded": args.bounded.name,
              "interpretation": "after-the-fact mathematical certificate; no claim about the original skip reason",
              "targets": len(rows),
              "omitted_baseline_unsat_budgets": sum(len(r["omitted_baseline_unsat_budgets"]) for r in rows),
              "certified_omitted_budgets": sum(len(r["certified_omissions"]) for r in rows),
              "open_omitted_budgets": sum(len(r["open_omissions"]) for r in rows),
              "per_target": rows}
    (args.outdir / "audit.json").write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: output[k] for k in ("targets", "omitted_baseline_unsat_budgets",
                                             "certified_omitted_budgets", "open_omitted_budgets")}, indent=2))


if __name__ == "__main__":
    main()
