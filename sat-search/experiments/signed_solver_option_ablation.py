#!/usr/bin/env python3
"""Serial paired ablations for selected signed-reconvergence solver controls.

Each treatment is paired with a fresh run of the current signed rule. Pair
order alternates to reduce order and thermal bias. The runner records complete
per-budget statistics and independently validates all emitted witnesses.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import percy_like_benchmark as bench  # noqa: E402


TARGETS = {
    "hypergraph-14": 6,
    "comparator-10": 7,
    "read-once-02": 4,
}
TREATMENTS = (
    "signed-blocking-literals",
    "signed-dynamic-lbd",
    "signed-tiered-lbd",
    "signed-factored-mux",
)
BASELINE = "signed-noreapply-minimum"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(target: dict, percy: Path, synsat: Path, cap: float, seed: int,
            variant: str) -> dict:
    started = time.perf_counter()
    result = bench.one(target, percy, synsat, cap, seed, variant, True)
    result["harness_seconds"] = time.perf_counter() - started
    return result["synsat"]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--percy", type=Path, required=True,
                        help="recorded for provenance; Percy is not rerun")
    parser.add_argument("--synsat", type=Path, required=True)
    parser.add_argument("--cap", type=float, default=30.0)
    parser.add_argument("--seeds", default="1,2")
    parser.add_argument("--output", type=Path, default=bench.OUT /
                        "signed-option-ablation-selected-cap30.jsonl")
    args = parser.parse_args()
    if args.cap <= 0 or not args.synsat.is_file() or not args.percy.is_file():
        parser.error("cap must be positive and both executable paths must exist")
    targets_by_name = {row["name"]: row for row in bench.load_targets("n5n8")}
    targets = [targets_by_name[name] for name in TARGETS]
    seeds = [int(value) for value in args.seeds.split(",")]
    if not seeds or len(set(seeds)) != len(seeds):
        parser.error("--seeds must be a nonempty list of distinct integers")

    manifest = {
        "schema": "signed-solver-option-ablation/1",
        "objective": "Isolate one solver control at a time on hard signed-rule cases and a held-out control.",
        "baseline": BASELINE,
        "baseline_flags": bench.VARIANTS[BASELINE],
        "treatments": {name: bench.VARIANTS[name] for name in TREATMENTS},
        "profile": bench.PROFILE,
        "targets": [{"name": target["name"], "n": target["n"],
                     "interest_budget": TARGETS[target["name"]],
                     "truth_table": target["tt"], "family": target["family"]}
                    for target in targets],
        "seeds": seeds,
        "per_process_hard_cap_seconds": args.cap,
        "workers": 1,
        "pair_order": "alternates baseline-first and treatment-first by pair index",
        "witness_check": "bench.one independently checks each SAT witness against all rows",
        "unsat_grade": "solver verdict only; no proof certificate emitted",
        "files_sha256": {"synsat": sha256(args.synsat.resolve()),
                         "percy_reference": sha256(args.percy.resolve())},
        "started_unix_seconds": time.time(),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    manifest_path = args.output.with_suffix(".manifest.json")
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    pair_index = 0
    with args.output.open("w", encoding="utf-8") as stream:
        for treatment in TREATMENTS:
            for target in targets:
                for seed in seeds:
                    baseline_first = pair_index % 2 == 0
                    variants = (BASELINE, treatment) if baseline_first else (treatment, BASELINE)
                    arms = {}
                    for variant in variants:
                        arms[variant] = execute(target, args.percy.resolve(), args.synsat.resolve(),
                                                args.cap, seed, variant)
                    row = {"pair_index": pair_index, "treatment": treatment,
                           "baseline_first": baseline_first, "seed": seed,
                           "target": target, "interest_budget": TARGETS[target["name"]],
                           "baseline": arms[BASELINE], "treated": arms[treatment]}
                    stream.write(json.dumps(row, sort_keys=True) + "\n")
                    stream.flush()
                    print(json.dumps({"pair": pair_index, "total_pairs": len(TREATMENTS) * len(targets) * len(seeds),
                                      "treatment": treatment, "target": target["name"], "seed": seed,
                                      "baseline_final": (arms[BASELINE].get("final") or {}).get("final"),
                                      "treated_final": (arms[treatment].get("final") or {}).get("final")}),
                          flush=True)
                    pair_index += 1


if __name__ == "__main__":
    main()
