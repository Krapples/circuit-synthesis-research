#!/usr/bin/env python3
"""Summarize the paired five- through eight-input SynSat/Percy runs.

The process-time totals are sums of per-target processes, not elapsed wall
time. SAT witnesses are counted only when the run's independent full-table
checker marked them valid. Solver UNSAT statuses are not DRUP-checked by these
benchmark runs.
"""
from __future__ import annotations

import argparse
import collections
import json
import statistics
from pathlib import Path
from typing import Any


FILES = {
    "baseline": "paired-n5n8-baseline-tablefile-cap30.jsonl",
    "constructive": "paired-n5n8-constructive-tablefile-cap30.jsonl",
    "recursive-constructive": "paired-n5n8-recursive-constructive-tablefile-cap30.jsonl",
    "full-noreapply-minimum": "paired-n5n8-full-noreapply-minimum-tablefile-cap30.jsonl",
    "signed-noreapply-minimum": "paired-n5n8-signed-noreapply-minimum-two-bit-tablefile-cap30.jsonl",
}
PERCY_SOURCE = "paired-n5n8-baseline-cap30.jsonl"


def verify_witness(row: dict[str, Any], key: str) -> bool:
    """Independently simulate an emitted AIG/chain on the complete table."""
    arm = row.get(key) or {}
    final = arm.get("final") or {}
    target = row["target"]
    n, truth = int(target["n"]), int(target["tt"], 16)
    gates = final.get("chain" if key == "percy" else "gates")
    out = final.get("out")
    if not isinstance(gates, list) or not isinstance(out, list) or len(out) != 2:
        return False
    values_by_row: list[list[int]] = []
    for row_index in range(1 << n):
        values = [(row_index >> i) & 1 for i in range(n)]
        for gate in gates:
            if len(gate) != 3:
                return False
            op, a, b = map(int, gate)
            if op not in (2, 4, 8, 14) or not (0 <= a < len(values)) or not (0 <= b < len(values)):
                return False
            values.append((op >> (values[a] + 2 * values[b])) & 1)
        values_by_row.append(values)
    wire = int(out[0]) - 1 if key == "percy" else int(out[0])
    inverted = int(out[1])
    if inverted not in (0, 1) or any(wire < 0 or wire >= len(v) for v in values_by_row):
        return False
    return all((values_by_row[r][wire] ^ inverted) == ((truth >> r) & 1)
               for r in range(1 << n))


def load_rows(path: Path) -> list[dict[str, Any]]:
    rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip()]
    errors = [r for r in rows if r.get("error")]
    if errors:
        raise ValueError(f"{path.name} contains {len(errors)} process errors; first: {errors[0]}")
    return rows


def arm_summary(rows: list[dict[str, Any]], key: str) -> dict[str, Any]:
    finals: collections.Counter[str] = collections.Counter()
    budgets: collections.Counter[str] = collections.Counter()
    seconds: collections.defaultdict[str, float] = collections.defaultdict(float)
    conflicts: collections.Counter[str] = collections.Counter()
    propagations: collections.Counter[str] = collections.Counter()
    family: dict[str, collections.Counter[str]] = collections.defaultdict(collections.Counter)
    by_n: dict[str, collections.Counter[str]] = collections.defaultdict(collections.Counter)
    process_sum = 0.0
    verified = 0
    gate_counts: list[int] = []
    for row in rows:
        arm = row.get(key)
        if arm is None:
            raise ValueError(f"missing {key} result for {row['target']['name']}")
        if arm.get("exit_code") not in (0, None) and not arm.get("external_timeout"):
            raise ValueError(f"{key} process failed for {row['target']['name']}: "
                             f"exit={arm.get('exit_code')} stderr={arm.get('stderr_tail', '')}")
        raw_final = arm.get("final")
        if not isinstance(raw_final, dict) or not raw_final.get("final"):
            raise ValueError(f"{key} has no final verdict for {row['target']['name']}: "
                             f"exit={arm.get('exit_code')} stderr={arm.get('stderr_tail', '')}")
        final = raw_final
        status = final["final"]
        finals[status] += 1
        target = row["target"]
        family[target["family"]][status] += 1
        by_n[str(target["n"])][status] += 1
        process_sum += float(arm.get("process_seconds", 0.0) or 0.0)
        if status == "SAT":
            if arm.get("witness_independently_verified") is not True:
                raise ValueError(f"unverified SAT witness: {target['name']} ({key})")
            if not verify_witness(row, key):
                raise ValueError(f"separate full-table witness simulation failed: {target['name']} ({key})")
            verified += 1
            gate_counts.append(int(final.get("steps", len(final.get("gates", final.get("chain", []))))))
        for budget in arm.get("budgets", []):
            bstatus = budget.get("status", "UNKNOWN")
            budgets[bstatus] += 1
            seconds[bstatus] += float(budget.get("seconds", budget.get("elapsed", 0)) or 0)
            conflicts[bstatus] += int(budget.get("conflicts", 0) or 0)
            propagations[bstatus] += int(budget.get("propagations", 0) or 0)
    return {
        "targets": sum(finals.values()),
        "final_statuses": dict(sorted(finals.items())),
        "final_statuses_by_input_count": {n: dict(sorted(c.items())) for n, c in sorted(by_n.items())},
        "final_statuses_by_family": {name: dict(sorted(c.items())) for name, c in sorted(family.items())},
        "process_seconds_sum_not_wall_time": round(process_sum, 6),
        "independently_verified_witnesses": verified,
        "witness_gate_counts": {
            "count": len(gate_counts),
            "sum": sum(gate_counts),
            "median": statistics.median(gate_counts) if gate_counts else None,
            "minimum": min(gate_counts) if gate_counts else None,
            "maximum": max(gate_counts) if gate_counts else None,
        },
        "budget_statuses": dict(sorted(budgets.items())),
        "budget_solver_seconds_by_status": {s: round(v, 6) for s, v in sorted(seconds.items())},
        "conflicts_by_status": dict(sorted(conflicts.items())),
        "propagations_by_status": dict(sorted(propagations.items())),
    }


def compare_variants(runs: dict[str, list[dict[str, Any]]]) -> dict[str, Any]:
    base = {r["target"]["name"]: r for r in runs["baseline"]}
    comparisons: dict[str, Any] = {}
    for variant in ("constructive", "recursive-constructive", "full-noreapply-minimum",
                    "signed-noreapply-minimum"):
        rows = {r["target"]["name"]: r for r in runs[variant]}
        if rows.keys() != base.keys():
            raise ValueError(f"{variant} target set differs from baseline")
        gate_deltas: list[int] = []
        process_ratios: list[float] = []
        improved = same = worse = newly_solved = lost_solved = 0
        for name, b in base.items():
            v = rows[name]
            bfinal, vfinal = b["synsat"].get("final") or {}, v["synsat"].get("final") or {}
            bsat, vsat = bfinal.get("final") == "SAT", vfinal.get("final") == "SAT"
            newly_solved += int(vsat and not bsat)
            lost_solved += int(bsat and not vsat)
            if bsat and vsat:
                delta = int(vfinal.get("steps", len(vfinal.get("gates", [])))) - int(
                    bfinal.get("steps", len(bfinal.get("gates", []))))
                gate_deltas.append(delta)
                if delta < 0:
                    improved += 1
                elif delta == 0:
                    same += 1
                else:
                    worse += 1
            bt = float(b["synsat"].get("process_seconds", 0) or 0)
            vt = float(v["synsat"].get("process_seconds", 0) or 0)
            if bt > 0:
                process_ratios.append(vt / bt)
        comparisons[variant] = {
            "common_targets": len(base),
            "newly_solved_vs_baseline": newly_solved,
            "baseline_solved_but_variant_not": lost_solved,
            "gate_count_comparison_on_jointly_solved": {
                "targets": len(gate_deltas), "variant_better": improved,
                "same": same, "worse": worse, "mean_delta_variant_minus_baseline":
                    (sum(gate_deltas) / len(gate_deltas)) if gate_deltas else None,
            },
            "process_time_ratio_variant_over_baseline": {
                "paired_targets": len(process_ratios),
                "median": statistics.median(process_ratios) if process_ratios else None,
                "geometric_mean": (statistics.geometric_mean(process_ratios)
                                    if process_ratios and all(x > 0 for x in process_ratios) else None),
            },
            "per_target_process_time_is_summed_across_runs": True,
        }
    return comparisons


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--results-dir", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    runs: dict[str, list[dict[str, Any]]] = {}
    manifests: dict[str, dict[str, Any]] = {}
    target_names: set[str] | None = None
    for name, filename in FILES.items():
        path = args.results_dir / filename
        rows = load_rows(path)
        names = {r["target"]["name"] for r in rows}
        if len(names) != len(rows):
            raise ValueError(f"duplicate targets in {filename}")
        if target_names is None:
            target_names = names
        elif names != target_names:
            raise ValueError(f"target names in {filename} differ from the other runs")
        runs[name] = rows
        mpath = path.with_suffix(".manifest.json")
        manifests[name] = json.loads(mpath.read_text(encoding="utf-8"))

    # Percy ran in the original paired baseline file. The corrected SynSat
    # runs use table-file for 7/8-input truth tables and intentionally skipped
    # repeating those Percy jobs.
    percy_rows = load_rows(args.results_dir / PERCY_SOURCE)
    percy_manifest = json.loads((args.results_dir / Path(PERCY_SOURCE).with_suffix(".manifest.json")).read_text(
        encoding="utf-8"))
    percy_by_name = {row["target"]["name"]: row for row in percy_rows}
    if percy_by_name.keys() != (target_names or set()):
        raise ValueError("Percy source target names differ from corrected SynSat runs")
    for name, rows in runs.items():
        if {r["target"]["name"] for r in rows} != percy_by_name.keys():
            raise ValueError(f"{name} target set differs from Percy")
        for row in rows:
            if row.get("percy") is not None:
                raise ValueError(f"corrected {name} run unexpectedly contains a Percy arm")
            if row["target"] != percy_by_name[row["target"]["name"]]["target"]:
                raise ValueError(f"target metadata differs for {name}/{row['target']['name']}")

    base_cap = manifests["baseline"].get("per_arm_wall_cap_seconds")
    base_seeds = manifests["baseline"].get("synsat_seeds")
    for name, manifest in manifests.items():
        if manifest.get("synsat_variant") != name:
            raise ValueError(f"{name} manifest labels a different SynSat variant")
        if manifest.get("percy_rerun") is not False:
            raise ValueError(f"{name} should use the previously paired Percy run")
        if manifest.get("target_count") != len(target_names or set()):
            raise ValueError(f"{name} manifest target count mismatch")
        if manifest.get("per_arm_wall_cap_seconds") != base_cap:
            raise ValueError(f"{name} cap differs from corrected v1 baseline")
        if manifest.get("synsat_seeds") != base_seeds:
            raise ValueError(f"{name} seed list differs from corrected v1 baseline")
    if percy_manifest.get("per_arm_wall_cap_seconds") != base_cap:
        raise ValueError("Percy run cap differs from corrected SynSat cap")
    if percy_manifest.get("target_count") != len(target_names or set()):
        raise ValueError("Percy manifest target count mismatch")

    runs["baseline-percy"] = [{"target": percy_by_name[name]["target"],
                               "percy": percy_by_name[name]["percy"]}
                              for name in sorted(percy_by_name)]

    arms: dict[str, Any] = {}
    for name in FILES:
        arms[name] = {"synsat": arm_summary(runs[name], "synsat")}
    arms["baseline-percy"] = {"percy": arm_summary(runs["baseline-percy"], "percy")}

    baseline_manifest = manifests["baseline"]
    # A small same-function v1 control was already collected in the earlier
    # five/six-input paired run. Preserve it as context while noting its
    # 60-second cap differs from this 30-second n5n8 sweep.
    control_path = args.results_dir / "paired-n5n6-baseline.jsonl"
    controls = {}
    if control_path.exists():
        control_rows = load_rows(control_path)
        control = next((r for r in control_rows if r["target"]["name"] == "hypergraph-07"), None)
        if control:
            controls["baseline_hypergraph_07"] = {
                "source": control_path.name,
                "note": "small v1 control from the earlier five/six-input paired sweep; its cap differs from the 30-second full corpus",
                "n": control["target"]["n"],
                "synsat_final": (control.get("synsat") or {}).get("final"),
                "synsat_process_seconds": (control.get("synsat") or {}).get("process_seconds"),
                "synsat_witness_independently_verified": (control.get("synsat") or {}).get("witness_independently_verified"),
                "percy_final": (control.get("percy") or {}).get("final"),
                "percy_process_seconds": (control.get("percy") or {}).get("process_seconds"),
                "percy_witness_independently_verified": (control.get("percy") or {}).get("witness_independently_verified"),
            }

    output = {
        "schema": "synsat-percy-n5n8-summary/1",
        "target_count": len(target_names or []),
        "target_names": sorted(target_names or []),
        "cap_policy": {
            "synsat": "strict external timeout at the manifest cap",
            "percy": "internal cap with up to 5 seconds wrapper cleanup grace",
            "matched_algorithm_cap_seconds": manifests["baseline"].get("per_arm_wall_cap_seconds"),
            "caveat": "process-time sums are not elapsed wall time; the Percy wrapper allows cleanup grace",
        },
        "unsat_certification": "UNSAT budget verdicts in these benchmark files are solver statuses only; no DRUP batch was run for them",
        "full_noreapply_scope": "--full-noreapply is evaluated only within increasing minimum search; these UNSAT budget verdicts are not DRUP-certified",
        "runs": arms,
        "comparisons_vs_frozen_v1": compare_variants({k: runs[k] for k in FILES}),
        "small_controls": controls,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"output": str(args.output), "targets": output["target_count"],
                      "runs": {name: arms[name]["synsat"]["final_statuses"] for name in FILES},
                      "percy": arms["baseline-percy"]["percy"]["final_statuses"]}, indent=2))


if __name__ == "__main__":
    main()
