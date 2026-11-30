"""Probe certificate-based monotone port bounds on the sole open L-meta-1343 case-B prefix."""

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time


HERE = Path(__file__).resolve().parent
SAT_SEARCH = HERE.parent
ROOT = SAT_SEARCH.parent
sys.path.insert(0, str(SAT_SEARCH))
sys.path.insert(0, str(HERE))

import cube_search as cs
import l1343_case_b_deeper_prefix as caseb


LEVELS = ("compatibility", "rank", "clique", "exact")
TARGET_PREFIX = (*caseb.PREFIX, (1, 6, 7))  # Opcode 1 is OR; this is the unique open continuation.


def file_sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_costs(label, *, level=None, certificate_output=False):
    terms = cs._anti(caseb.MASKS)
    start_cost = time.perf_counter()
    costs = cs.port_costs(
        terms,
        mono=True,
        separation=True,
        certificate_level=level,
        certificate_output=certificate_output,
    )
    cost_seconds = time.perf_counter() - start_cost
    return costs, {
        "label": label,
        "certificate_level": level,
        "certificate_output": certificate_output,
        "port_subsets": len(costs),
        "port_cost_seconds": round(cost_seconds, 6),
    }


def timed_bound(label, costs, *, level=None, certificate_output=False, ordered=False):
    cs.ORDERED[0] = ordered
    start_bound = time.perf_counter()
    bound = cs.multi_gate_lb(caseb.MASKS, TARGET_PREFIX, 2, port=costs)
    bound_seconds = time.perf_counter() - start_bound
    return {
        "label": label,
        "certificate_level": level,
        "certificate_output": certificate_output,
        "ordered": ordered,
        "port_subsets": len(costs),
        "prefix_bound": bound,
        "prefix_bound_seconds": round(bound_seconds, 6),
    }


def run(output):
    terms = cs._anti(caseb.MASKS)
    if caseb.shard.n != 11 or cs.rterms_support(terms).bit_count() != 11:
        raise AssertionError("unexpected L-meta-1343 target scope")
    if len(TARGET_PREFIX) != 4 or caseb.BUDGET != 18:
        raise AssertionError("unexpected fixed prefix or exact gate budget")

    profiles = [("monotone-baseline", None, False, (False,))]
    profiles.extend((level, level, False, (False, True)) for level in LEVELS)
    profiles.extend((f"{level}-with-output", level, True, (False, True))
                    for level in ("rank", "clique", "exact"))
    rows = []
    cost_rows = []
    for label, level, certificate_output, ordered_modes in profiles:
        costs, cost_record = build_costs(
            label, level=level, certificate_output=certificate_output)
        cost_rows.append(cost_record)
        for ordered in ordered_modes:
            ordered_label = f"{label}-ordered" if ordered else label
            rows.append(timed_bound(ordered_label, costs, level=level,
                                    certificate_output=certificate_output, ordered=ordered))

    record = {
        "task": "L-meta-1343-case-b-hard-cube",
        "scope": {
            "inputs": 11,
            "positive_minterm_count": len(caseb.MASKS),
            "prefix": [list(gate) for gate in TARGET_PREFIX],
            "remaining_gate_budget": caseb.BUDGET - len(TARGET_PREFIX),
            "exact_total_gate_budget": caseb.BUDGET,
        },
        "question": "Do complete-monotone certificate port costs strengthen the forced-prefix lower bound?",
        "cost_profiles": cost_rows,
        "baseline_ordered_prefix_bound": cs.ordered_prefix_bound(
            caseb.shard.n, caseb.MASKS, TARGET_PREFIX),
        "source_sha256": {
            str(path.relative_to(ROOT)): file_sha256(path)
            for path in (Path(__file__), SAT_SEARCH / "cube_search.py",
                         SAT_SEARCH / "port_certificates.py",
                         SAT_SEARCH / "experiments" / "l1343_case_b_deeper_prefix.py")
        },
        "results": rows,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"output": str(output), "cost_profiles": cost_rows,
                      "results": rows}, indent=2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    run(args.output)


if __name__ == "__main__":
    main()
