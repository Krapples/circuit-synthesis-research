#!/usr/bin/env python3
"""Experimental semantic-sharing decoder for cofactor circuit prefixes.

Functions:
  wire_tables(n, prefix_gates): simulate a topological AIG prefix over all rows.
  derive_decoder_table(n, target, prefix_gates, selected_wires): construct the
    partial truth/care table induced by the selected signal signature.
  check_signature_criterion(...): independently check every row pair against
    the exact fiber-constancy criterion.
  synthesize_and_compose(...): ask the existing SynSat constructive CLI for a
    decoder on at most six selected wires, inline it after the prefix, and
    independently simulate the complete candidate on all 2^n inputs.

Model: free input/output complement and two-input AND AIG gates. Gate truth
tables 2, 4, 8, and 14 are accepted; complemented edges are represented by the
CLI witness's output polarity and by the truth-table gate encoding. This is an
opt-in research prototype. A failed bounded decoder search is inconclusive.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path
from typing import Sequence

AIG_OPS = {2, 4, 8, 14}


def parse_tt(n: int, value: str | int) -> int:
    if not 0 <= n <= 8:
        raise ValueError("n must be in 0..8")
    table = int(value, 0) if isinstance(value, str) else value
    if table < 0 or table >> (1 << n):
        raise ValueError("truth table has bits outside its 2^n rows")
    return table


def _mask(n: int) -> int:
    return (1 << (1 << n)) - 1


def wire_tables(n: int, prefix_gates: Sequence[Sequence[int]]) -> list[int]:
    """Evaluate a topological prefix; wire IDs are PIs then gate outputs."""
    if not 0 <= n <= 8:
        raise ValueError("n must be in 0..8")
    mask = _mask(n)
    values = [sum(((row >> i) & 1) << row for row in range(1 << n)) for i in range(n)]
    for gi, gate in enumerate(prefix_gates):
        if len(gate) != 3:
            raise ValueError(f"prefix gate {gi} must be [truth_table, fanin0, fanin1]")
        op, a, b = map(int, gate)
        if op not in AIG_OPS or not (0 <= a < b < len(values)):
            raise ValueError(f"invalid AIG gate at prefix index {gi}: {gate}")
        av, bv = values[a], values[b]
        values.append(sum(((op >> (((av >> row) & 1) + 2 * ((bv >> row) & 1))) & 1) << row
                          for row in range(1 << n)) & mask)
    return values


def derive_decoder_table(n: int, target: int, prefix_gates: Sequence[Sequence[int]],
                         selected_wires: Sequence[int]) -> tuple[int, int] | None:
    """Return (decoder truth bits, care bits), or None on a signature conflict.

    Decoder variable i is selected_wires[i]. Unreachable signatures are don't
    cares. If equal signatures imply different target values, no decoder over
    this selected interface can represent the target.
    """
    target = parse_tt(n, target)
    if not 1 <= len(selected_wires) <= 6:
        raise ValueError("decoder width must be 1..6 for current SynSat CLI support")
    values = wire_tables(n, prefix_gates)
    if len(set(selected_wires)) != len(selected_wires):
        raise ValueError("selected wire IDs must be distinct")
    if any(w < 0 or w >= len(values) for w in selected_wires):
        raise ValueError("selected wire ID is outside the prefix")
    truth = care = 0
    labels: dict[int, int] = {}
    for row in range(1 << n):
        signature = sum(((values[w] >> row) & 1) << i for i, w in enumerate(selected_wires))
        label = (target >> row) & 1
        if signature in labels and labels[signature] != label:
            return None
        labels[signature] = label
        care |= 1 << signature
        truth |= label << signature
    return truth, care


def check_signature_criterion(n: int, target: int, prefix_gates: Sequence[Sequence[int]],
                              selected_wires: Sequence[int]) -> bool:
    """Independent O(2^(2n)) row-pair check of signature fiber constancy."""
    target = parse_tt(n, target)
    values = wire_tables(n, prefix_gates)
    signatures = [sum(((values[w] >> r) & 1) << i for i, w in enumerate(selected_wires))
                  for r in range(1 << n)]
    outputs = [(target >> r) & 1 for r in range(1 << n)]
    return all(signatures[a] != signatures[b] or outputs[a] == outputs[b]
               for a in range(1 << n) for b in range(a))


def verify_circuit(n: int, target: int, gates: Sequence[Sequence[int]], out: Sequence[int] | None,
                   constant: int | None = None) -> bool:
    """Independent full-table evaluator for a composed witness."""
    target = parse_tt(n, target)
    values = wire_tables(n, gates)
    if constant is not None:
        output = _mask(n) if constant else 0
    else:
        if out is None or len(out) != 2:
            return False
        node, inverted = map(int, out)
        if node < 0 or node >= len(values) or inverted not in (0, 1):
            return False
        output = values[node] ^ (_mask(n) if inverted else 0)
    return output == target


def synthesize_and_compose(n: int, target: int, prefix_gates: Sequence[Sequence[int]],
                           selected_wires: Sequence[int], synsat_cli: str | Path,
                           decoder_gate_cap: int = 12, attempt_cap: int = 50000) -> dict | None:
    """Synthesize a partial decoder and append it; return None if unavailable.

    Uses --table-file, so decoder don't cares are represented exactly. The
    SynSat executable currently supports constructive truth-table synthesis up
    to six inputs; original target n may be 5..8. All outcomes are witness-only.
    """
    if not check_signature_criterion(n, target, prefix_gates, selected_wires):
        return None
    partial = derive_decoder_table(n, target, prefix_gates, selected_wires)
    if partial is None:
        raise AssertionError("independent criterion and signature map disagree")
    truth, care = partial
    m = len(selected_wires)
    lines = [f"{r} {(truth >> r) & 1}" for r in range(1 << m) if (care >> r) & 1]
    with tempfile.TemporaryDirectory(prefix="synsat-shared-decoder-") as td:
        table_path = Path(td) / "decoder.table"
        table_path.write_text("\n".join(lines) + "\n", encoding="ascii")
        cmd = [str(synsat_cli), "--n", str(m), "--table-file", str(table_path),
               "--max", str(decoder_gate_cap), "--construct-only", "--constructive",
               "--recursive-constructive", "--constructive-attempts", str(attempt_cap)]
        run = subprocess.run(cmd, text=True, capture_output=True, check=False)
        records = []
        for line in run.stdout.splitlines():
            try:
                item = json.loads(line)
            except json.JSONDecodeError:
                continue
            if item.get("final") == "WITNESS":
                records.append(item)
        if run.returncode != 0 or not records:
            return None
        witness = records[-1]

    composed = [list(map(int, g)) for g in prefix_gates]
    wire_map = list(map(int, selected_wires))
    for op, a, b in witness.get("gates", []):
        if not (0 <= a < len(wire_map) and 0 <= b < len(wire_map)):
            return None
        aa, bb = wire_map[a], wire_map[b]
        if aa > bb:
            aa, bb = bb, aa
            op = (op & 9) | ((op & 2) << 1) | ((op & 4) >> 1)
        composed.append([int(op), aa, bb])
        # After appending this decoder gate, its output is the last wire in
        # the original-input-plus-gate indexing used by wire_tables().
        wire_map.append(n + len(composed) - 1)
    out = witness.get("out")
    constant = witness.get("constant")
    mapped_out = None if out is None else [wire_map[int(out[0])], int(out[1])]
    if not verify_circuit(n, target, composed, mapped_out, constant):
        raise RuntimeError("composed candidate failed independent full-table verification")
    return {"gates": composed, "out": mapped_out, "constant": constant,
            "decoder_gates": witness["steps"], "synsat_method": witness.get("method"),
            "selected_wires": list(selected_wires), "command": cmd}


def self_check() -> None:
    """Small exhaustive criterion check and an assembled decoder smoke check."""
    # For every 2-input target, compare the signature-map result with a
    # separate row-pair predicate on the two primary-input signature.
    n = 2
    for target in range(1 << (1 << n)):
        got = derive_decoder_table(n, target, [], [0, 1]) is not None
        # The pairwise path independently reconstructs input signatures.
        want = check_signature_criterion(n, target, [], [0, 1])
        assert got == want
    # A single x0 signal cannot decode target x1, so conflicting fiber labels
    # must be detected by both implementations.
    other_input = 0b1100  # rows 2 and 3 set primary input wire 1
    assert derive_decoder_table(n, other_input, [], [0]) is None
    assert not check_signature_criterion(n, other_input, [], [0])
    # Prefix h = x0 & x1, decoder input is h and x0. F=h; decoder is identity.
    target = 0b1000
    prefix = [[8, 0, 1]]
    assert derive_decoder_table(n, target, prefix, [2]) == (0b10, 0b11)
    assert check_signature_criterion(n, target, prefix, [2])


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-check", action="store_true")
    ap.add_argument("--n", type=int)
    ap.add_argument("--tt", help="target truth table in hexadecimal or Python integer syntax")
    ap.add_argument("--prefix", help="JSON file containing [[truth_table, fanin0, fanin1], ...]")
    ap.add_argument("--signals", help="comma-separated selected wire IDs")
    ap.add_argument("--synsat", help="path to synsat_synth_cli")
    ap.add_argument("--decoder-cap", type=int, default=12)
    args = ap.parse_args()
    if args.self_check:
        self_check()
        print("semantic-sharing criterion checks passed")
        return
    if None in (args.n, args.tt, args.signals, args.synsat):
        ap.error("synthesis requires --n, --tt, --signals, and --synsat")
    prefix = json.loads(Path(args.prefix).read_text()) if args.prefix else []
    signals = [int(x) for x in args.signals.split(",") if x]
    result = synthesize_and_compose(args.n, parse_tt(args.n, args.tt), prefix, signals,
                                    args.synsat, args.decoder_cap)
    print(json.dumps(result or {"final": "NO_WITNESS_OR_INCONSISTENT_INTERFACE"}))


if __name__ == "__main__":
    main()
