#!/usr/bin/env python3
"""Experimental checkable one-fork lower bound for complete Boolean functions.

Model: an acyclic free-NOT two-input AND circuit (AIG), with each AND costing
one gate and complemented input/output edges free. For a nonconstant function
with s essential inputs, the ordinary support bound gives at least s-1 gates;
if the function is binate, a circuit with exactly s-1 gates is a read-once tree
and therefore unate. The Sol-reviewed one-fork argument excludes exactly s
gates if either at least s-1 inputs are binate, or every possible fork-support
set A (nonempty, containing all binate inputs, |A|<=s-2) yields at least three
distinct cofactors. A successful result certifies minimum >= s+1.

This is an experimental checker, not production pruning. Certificates carry
the complete truth table and recomputable support/cofactor evidence. Failure
to certify means OPEN; it is not evidence that an s-gate circuit exists.
"""
from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
from typing import Any


MAX_INPUTS = 8


def parse_truth(n: int, value: str | int) -> int:
    if not 0 <= n <= MAX_INPUTS:
        raise ValueError(f"n must be in 0..{MAX_INPUTS}")
    truth = int(value, 0) if isinstance(value, str) else int(value)
    if truth < 0 or truth >> (1 << n):
        raise ValueError("truth table has bits outside the 2^n rows")
    return truth


def eval_bit(truth: int, row: int) -> int:
    return (truth >> row) & 1


def support_and_binate(n: int, truth: int) -> tuple[list[int], list[int]]:
    support: list[int] = []
    binate: list[int] = []
    for x in range(n):
        up = down = False
        for row in range(1 << n):
            if row & (1 << x):
                continue
            lo, hi = eval_bit(truth, row), eval_bit(truth, row | (1 << x))
            up |= lo == 0 and hi == 1
            down |= lo == 1 and hi == 0
        if up or down:
            support.append(x)
            if up and down:
                binate.append(x)
    return support, binate


def project_support(n: int, truth: int, support: list[int]) -> int:
    """Return the function on support variables in their listed order."""
    result = 0
    for assignment in range(1 << len(support)):
        row = 0
        for j, x in enumerate(support):
            row |= ((assignment >> j) & 1) << x
        result |= eval_bit(truth, row) << assignment
    return result


def cofactor_values(support_truth: int, s: int, subset: tuple[int, ...]) -> list[int]:
    remaining = [x for x in range(s) if x not in subset]
    out: list[int] = []
    for fixed in range(1 << len(subset)):
        table = 0
        for rem in range(1 << len(remaining)):
            assignment = 0
            for j, x in enumerate(subset):
                assignment |= ((fixed >> j) & 1) << x
            for j, x in enumerate(remaining):
                assignment |= ((rem >> j) & 1) << x
            table |= eval_bit(support_truth, assignment) << rem
        out.append(table)
    return out


def make_certificate(n: int, truth: int, name: str = "") -> dict[str, Any]:
    truth = parse_truth(n, truth)
    rows = 1 << n
    if truth == 0 or truth == (1 << rows) - 1:
        return {"schema": "one-fork-cofactor-bound/1", "target": name, "n": n,
                "truth": f"{truth:0{(rows + 3) // 4}x}", "status": "NOT_APPLICABLE",
                "reason": "constant target"}
    support, binate = support_and_binate(n, truth)
    s = len(support)
    compressed = project_support(n, truth, support)
    # Convert original variable IDs to positions in the reduced support table.
    binate_positions = [support.index(x) for x in binate]
    evidence: list[dict[str, Any]] = []
    if not binate_positions:
        route = "no-binate-inputs"
    elif len(binate_positions) >= s - 1:
        route = "too-many-binate-inputs"
    else:
        candidates = []
        for size in range(max(1, len(binate_positions)), s - 1):
            candidates.extend(subset for subset in itertools.combinations(range(s), size)
                              if set(binate_positions).issubset(subset))
        for subset in candidates:
            values = cofactor_values(compressed, s, subset)
            distinct = len(set(values))
            evidence.append({"A_support_positions": list(subset),
                             "A_original_variables": [support[x] for x in subset],
                             "distinct_cofactors": distinct,
                             "cofactor_tables_hex": [f"{v:x}" for v in sorted(set(values))]})
        if not evidence:
            # No set can contain every binate input within |A|<=s-2.
            route = "no-admissible-fork-support"
        elif all(item["distinct_cofactors"] >= 3 for item in evidence):
            route = "three-cofactor-separation"
        else:
            route = "open-two-or-fewer-cofactors"
    certified = route in {"too-many-binate-inputs", "no-admissible-fork-support",
                          "three-cofactor-separation"}
    return {"schema": "one-fork-cofactor-bound/1", "target": name, "n": n,
            "truth": f"{truth:0{(rows + 3) // 4}x}", "status": "CERTIFIED" if certified else "OPEN",
            "basis": "free-NOT two-input AND AIG", "essential_support": support,
            "support_size": s, "binate_inputs": binate, "route": route,
            "candidate_A_count": len(evidence), "candidate_A_evidence": evidence,
            "lower_bound": s + 1 if certified else None}


def verify_certificate(cert: dict[str, Any]) -> bool:
    """Independent row-oriented verifier for the compact certificate."""
    if cert.get("schema") != "one-fork-cofactor-bound/1":
        return False
    try:
        n = int(cert["n"])
        truth = parse_truth(n, int(cert["truth"], 16))
    except (KeyError, TypeError, ValueError):
        return False
    rows = 1 << n
    if truth in (0, (1 << rows) - 1):
        return cert.get("status") == "NOT_APPLICABLE" and cert.get("reason") == "constant target"

    # Recompute essential variables directly from paired rows.
    essential: list[int] = []
    updown: dict[int, tuple[bool, bool]] = {}
    for variable in range(n):
        rises = falls = False
        is_essential = False
        mask = 1 << variable
        for assignment in range(rows):
            if assignment & mask:
                continue
            y0, y1 = (truth >> assignment) & 1, (truth >> (assignment | mask)) & 1
            if y0 != y1:
                is_essential = True
                rises |= y0 < y1
                falls |= y0 > y1
        if is_essential:
            essential.append(variable)
        updown[variable] = rises, falls
    binate = [x for x in essential if all(updown[x])]
    if essential != cert.get("essential_support") or binate != cert.get("binate_inputs"):
        return False
    s = len(essential)

    # Construct reduced truth table without calling project_support().
    reduced = 0
    for reduced_row in range(1 << s):
        original = sum(((reduced_row >> j) & 1) << x for j, x in enumerate(essential))
        reduced |= ((truth >> original) & 1) << reduced_row
    binate_positions = {essential.index(x) for x in binate}
    if not binate_positions:
        route, evidence = "no-binate-inputs", []
    elif len(binate_positions) >= s - 1:
        route, evidence = "too-many-binate-inputs", []
    else:
        sets = [a for size in range(max(1, len(binate_positions)), s - 1)
                for a in itertools.combinations(range(s), size)
                if binate_positions.issubset(a)]
        evidence = []
        for a in sets:
            left = [i for i in range(s) if i not in a]
            unique = set()
            for fixed in range(1 << len(a)):
                table = 0
                for free_row in range(1 << len(left)):
                    whole = 0
                    for j, bit in enumerate(a):
                        whole |= ((fixed >> j) & 1) << bit
                    for j, bit in enumerate(left):
                        whole |= ((free_row >> j) & 1) << bit
                    table |= ((reduced >> whole) & 1) << free_row
                unique.add(table)
            evidence.append({"A_support_positions": list(a),
                             "A_original_variables": [essential[i] for i in a],
                             "distinct_cofactors": len(unique),
                             "cofactor_tables_hex": [f"{v:x}" for v in sorted(unique)]})
        if not evidence:
            route = "no-admissible-fork-support"
        elif all(e["distinct_cofactors"] >= 3 for e in evidence):
            route = "three-cofactor-separation"
        else:
            route = "open-two-or-fewer-cofactors"
    certified = route in {"too-many-binate-inputs", "no-admissible-fork-support",
                          "three-cofactor-separation"}
    expected_status = "CERTIFIED" if certified else "OPEN"
    expected_lower = s + 1 if certified else None
    return (route == cert.get("route") and evidence == cert.get("candidate_A_evidence")
            and len(evidence) == cert.get("candidate_A_count")
            and expected_status == cert.get("status")
            and expected_lower == cert.get("lower_bound"))


def load_npn4() -> list[tuple[str, int, int]]:
    path = Path(__file__).resolve().parents[1] / "results" / "baselines" / "screen_npn4_clean.jsonl"
    rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    targets: dict[str, tuple[str, int, int]] = {}
    for row in rows:
        if row.get("family") != "npn4" or row.get("n") not in (2, 3, 4):
            continue
        name = row["name"]
        tt = int(name.removeprefix("npn4-"), 16)
        targets[name] = (name, 4, tt)
    if len(targets) != 165:
        raise RuntimeError(f"expected 165 nonconstant NPN4 classes, found {len(targets)}")
    return list(targets.values())


def load_n5n8() -> list[tuple[str, int, int]]:
    path = Path(__file__).resolve().parents[1] / "results" / "synthesis_cases.json"
    targets = []
    for row in json.loads(path.read_text(encoding="utf-8")):
        n = int(row["n"])
        if 5 <= n <= 8 and int(row["known"]) == (1 << (1 << n)) - 1:
            targets.append((row["name"], n, int(row["truth"])))
    if len(targets) != 72:
        raise RuntimeError(f"expected 72 complete n=5..8 targets, found {len(targets)}")
    return targets


def self_check() -> None:
    # The 3-input multiplexer checks the important non-overclaim: its selector
    # is the unique binate input and A={selector} yields exactly two cofactors.
    mux = 0
    for row in range(8):
        mux |= ((((row >> 1) & 1) if (row & 1) else ((row >> 2) & 1)) << row)
    mux_certificate = make_certificate(3, mux, "mux3")
    assert mux_certificate["status"] == "OPEN" and verify_certificate(mux_certificate)
    # Three-input parity has all three variables binate; this gives the simple
    # no-admissible-fork case of the reviewed theorem.
    parity = 0b10010110
    cert = make_certificate(3, parity, "parity3")
    assert cert["status"] == "CERTIFIED" and cert["lower_bound"] == 4
    assert verify_certificate(cert)
    parity_certificate = cert
    # Enumerate normalized 3-input AIG signal sets by gate depth, identifying
    # each wire with its free complement. Every possible one-gate signed AND
    # is represented by one of the eight minterm/maxterm truth tables.
    mask = 0xff
    columns = [sum(((row >> x) & 1) << row for row in range(8)) for x in range(3)]
    canon = lambda value: min(value, value ^ mask)
    initial = frozenset(canon(value) for value in columns)
    states = {initial}
    minimum = {signal: 0 for signal in initial}
    gate_ops = (1, 2, 4, 7, 8, 11, 13, 14)
    for depth in range(1, 4):
        following = set()
        for state in states:
            wires = sorted(state)
            for i, lhs in enumerate(wires):
                for rhs in wires[i:]:
                    for op in gate_ops:
                        result = 0
                        for row in range(8):
                            a, b = (lhs >> row) & 1, (rhs >> row) & 1
                            result |= ((op >> (a + 2 * b)) & 1) << row
                        signal = canon(result)
                        if signal in state:
                            continue
                        next_state = frozenset((*state, signal))
                        following.add(next_state)
                        minimum[signal] = min(minimum.get(signal, depth), depth)
        states = following
    for truth in range(256):
        cert = make_certificate(3, truth)
        if cert["status"] == "CERTIFIED":
            assert minimum.get(canon(truth), 99) > cert["support_size"], (truth, cert, minimum.get(canon(truth)))
            assert verify_certificate(cert)
    # Corrupting a recomputable claim must be rejected.
    bad = dict(parity_certificate)
    bad["lower_bound"] = 3
    assert not verify_certificate(bad)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-check", action="store_true")
    ap.add_argument("--kind", choices=("npn4", "n5n8"))
    ap.add_argument("--out", type=Path)
    ap.add_argument("--verify", type=Path, help="verify one JSON certificate")
    args = ap.parse_args()
    if args.self_check:
        self_check()
        print("one-fork checker self-check passed")
        return
    if args.verify:
        cert = json.loads(args.verify.read_text(encoding="utf-8"))
        print(json.dumps({"verified": verify_certificate(cert), "target": cert.get("target"),
                          "status": cert.get("status"), "lower_bound": cert.get("lower_bound")}))
        return
    if not args.kind:
        ap.error("select --kind npn4 or n5n8, or pass --verify")
    targets = load_npn4() if args.kind == "npn4" else load_n5n8()
    certificates = [make_certificate(n, truth, name) for name, n, truth in targets]
    for cert in certificates:
        if cert["status"] != "NOT_APPLICABLE" and not verify_certificate(cert):
            raise RuntimeError(f"independent verifier rejected {cert['target']}")
    from collections import Counter
    counts = Counter(c["status"] for c in certificates)
    routes = Counter(c.get("route", c.get("reason")) for c in certificates)
    output = {"schema": "one-fork-cofactor-corpus-audit/1", "kind": args.kind,
              "basis": "free-NOT two-input AND AIG", "target_count": len(certificates),
              "status_counts": dict(counts), "route_counts": dict(routes),
              "certificates": certificates}
    rendered = json.dumps(output, indent=2) + "\n"
    if args.out:
        args.out.write_text(rendered, encoding="utf-8")
    print(json.dumps({"kind": args.kind, "target_count": len(certificates),
                      "status_counts": dict(counts), "route_counts": dict(routes),
                      "out": str(args.out) if args.out else None}, indent=2))


if __name__ == "__main__":
    main()
