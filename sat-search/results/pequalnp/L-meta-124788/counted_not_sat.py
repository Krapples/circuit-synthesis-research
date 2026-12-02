"""Direct counted-NOT SAT encoding for L-meta-124788, with DRUP export.

The required --solver selects a PySAT CDCL backend. It does not select between
the SynSat and Percy synthesis engines; those rankings are tracked separately.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter, process_time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "sat-search"))

import cube_search as cs  # noqa: E402
from pysat.card import CardEnc  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

HERE = Path(__file__).resolve().parent


def target_labels():
    return {int(row): int(value) for row, value in
            (line.split() for line in (HERE / "care-table.txt").read_text().splitlines())}


def build_instance(n, labels, budget, not_limit, *, live_gates=False):
    output, pool, clauses, ops, select = cs.build(
        n, budget, colex_from=budget, require_used=False)
    clauses = [[clause] if isinstance(clause, int) else clause for clause in clauses]
    not_vars = [gate[2] for gate in ops.values()]
    if not_vars and not_limit < len(not_vars):
        clauses.extend([[c] if isinstance(c, int) else c for c in
                        CardEnc.atmost(not_vars, bound=not_limit, vpool=pool).clauses])
    out_select = None
    if live_gates:
        # Acyclicity makes local later-consumer constraints equivalent to every
        # earlier gate lying in the final output's transitive fanin cone.
        for wire in range(n, output):
            clauses.append([select[later, side][wire]
                            for later in range(wire + 1, output + 1)
                            for side in range(2)])
    else:
        out_select = [pool.id(("output", wire)) for wire in range(output + 1)]
        clauses.extend([[c] if isinstance(c, int) else c for c in
                        CardEnc.equals(out_select, 1, vpool=pool).clauses])
    for row, target in sorted(labels.items()):
        values = [pool.id(("value", row, wire)) for wire in range(output + 1)]
        clauses.extend([values[i] if (row >> i) & 1 else -values[i]]
                       for i in range(n))
        clauses.extend(cs.truth_gate_clauses(row, values, pool, ops, select))
        if out_select is None:
            clauses.append([values[output] if target else -values[output]])
        else:
            clauses.extend([[-out_select[wire], values[wire] if target else -values[wire]]
                            for wire in range(output + 1)])
    return output, pool, clauses, ops, select, out_select


def pin_candidate_structure(candidate, n, ops, select, out_select, output):
    """Return unit clauses for a candidate's gate structure and output.

    This is a positive-control aid: it checks that the truth-table encoding accepts a
    known witness without asking CDCL to rediscover its topology.
    """
    names = {"and": 0, "or": 1, "not": 2}
    if len(candidate["gates"]) > len(ops):
        raise ValueError("candidate has more gates than the slot budget")
    units = []
    for offset, gate in enumerate(candidate["gates"]):
        name, *inputs = gate
        wire = n + offset
        if name not in names:
            raise ValueError(f"unsupported gate {name!r}")
        if len(inputs) != (1 if name == "not" else 2):
            raise ValueError(f"wrong fanin count for {name!r}")
        op = names[name]
        units.append([ops[wire][op]])
        if name == "not":
            fanins = [inputs[0], inputs[0]]
        else:
            fanins = sorted(inputs)
        for side, fanin in enumerate(fanins):
            if not 0 <= fanin < wire:
                raise ValueError(f"gate {wire} has non-topological input {fanin}")
            units.append([select[wire, side][fanin]])
    out = candidate["output_wire"]
    if out_select is None:
        if out != output:
            raise ValueError("candidate output is not the fixed final gate")
    else:
        if not 0 <= out < len(out_select):
            raise ValueError(f"candidate output wire {out} is outside the encoding")
        units.append([out_select[out]])
    return units


def write_dimacs(path, variables, clauses):
    with path.open("w", encoding="ascii", newline="\n") as stream:
        stream.write(f"p cnf {variables} {len(clauses)}\n")
        for clause in clauses:
            stream.write(" ".join(map(str, clause)) + " 0\n")


def decode_witness(n, output, model, ops, select, out_select, labels):
    true = set(lit for lit in model if lit > 0)
    if out_select is None:
        out = output
    else:
        selected_outputs = [wire for wire, lit in enumerate(out_select) if lit in true]
        assert len(selected_outputs) == 1, selected_outputs
        out = selected_outputs[0]
    op_of, args_of = {}, {}
    for wire, types in ops.items():
        op_of[wire] = next(op for op, lit in enumerate(types) if lit in true)
        args_of[wire] = tuple(next(i for i, lit in enumerate(select[wire, side])
                                   if lit in true) for side in range(2))

    live = set()
    def mark(wire):
        if wire < n or wire in live:
            return
        live.add(wire)
        op = op_of[wire]
        mark(args_of[wire][0])
        if op != 2:
            mark(args_of[wire][1])

    mark(out)
    remap = {i: i for i in range(n)}
    gates = []
    for wire in sorted(live):
        op = op_of[wire]
        args = args_of[wire]
        name = ("and", "or", "not")[op]
        gate_inputs = [remap[args[0]]]
        if op != 2:
            gate_inputs.append(remap[args[1]])
        gates.append([name, *gate_inputs])
        remap[wire] = n + len(gates) - 1
    candidate = {"gate_count": len(gates), "inputs": "rows 0..5, columns 6..11",
                 "gates": gates, "output_wire": remap[out],
                 "not_count": sum(g[0] == "not" for g in gates)}
    for row, target in labels.items():
        values = [(row >> i) & 1 for i in range(n)]
        for op, *inputs in gates:
            if op == "and":
                value = values[inputs[0]] & values[inputs[1]]
            elif op == "or":
                value = values[inputs[0]] | values[inputs[1]]
            else:
                value = 1 - values[inputs[0]]
            values.append(value)
        assert values[candidate["output_wire"]] == target, (row, target)
    return candidate


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--budget", type=int, default=17,
                        help="number of gate slots; unused slots are allowed and output may be any wire")
    parser.add_argument("--not-limit", type=int, default=1)
    parser.add_argument("--mode", choices=("at-most", "live"), default="at-most",
                        help="at-most: arbitrary output and unused slots; live: exact slots, final output, every gate live")
    parser.add_argument("--solver", required=True,
                        help="explicit PySAT CDCL backend, chosen for this encoding's measured workload")
    parser.add_argument("--prefix", default=str(HERE / "direct17"))
    parser.add_argument("--pin-known", action="store_true",
                        help="pin the verified 18-gate witness as a positive encoding control")
    parser.add_argument("--smoke", action="store_true",
                        help="check proof export on a 2-input, zero-gate UNSAT control")
    args = parser.parse_args()

    if args.smoke:
        n, labels, budget, not_limit = 2, {0: 0, 1: 0, 2: 0, 3: 1}, 0, 0
    else:
        n, labels, budget, not_limit = 12, target_labels(), args.budget, args.not_limit

    output, pool, clauses, ops, select, out_select = build_instance(
        n, labels, budget, not_limit, live_gates=args.mode == "live")
    if args.pin_known:
        candidate = json.loads((HERE / "candidate-18-one-not.json").read_text())
        clauses.extend(pin_candidate_structure(candidate, n, ops, select, out_select, output))
    prefix = Path(args.prefix)
    prefix.parent.mkdir(parents=True, exist_ok=True)
    cnf_path = prefix.with_suffix(".cnf")
    proof_path = prefix.with_suffix(".drup")
    write_dimacs(cnf_path, pool.top, clauses)

    wall0, cpu0 = perf_counter(), process_time()
    with Solver(name=args.solver, bootstrap_with=clauses, with_proof=True) as solver:
        sat = solver.solve()
        stats = solver.accum_stats() or {}
        model = solver.get_model() if sat else None
        proof = solver.get_proof() if not sat else None
    if sat:
        witness = decode_witness(n, output, model, ops, select, out_select, labels)
        print(json.dumps({"status": "SAT", "mode": args.mode, "budget": budget, "not_limit": not_limit,
                          "gates": witness["gate_count"], "witness": witness,
                          "seconds": perf_counter() - wall0,
                          "cpu_seconds": process_time() - cpu0, "stats": stats}))
        return 0

    proof_text = "\n".join(proof)
    if not any(line.strip() == "0" for line in proof):
        proof_text = proof_text + ("\n" if proof_text else "") + "0"
    proof_path.write_text(proof_text + "\n", encoding="ascii")
    checker = ROOT / "sat-search/native/experimental_cdcl/build/Release/synsat_drup_check.exe"
    checked = subprocess.run([str(checker), str(cnf_path), str(proof_path)],
                             text=True, capture_output=True)
    result = {"status": "UNSAT", "mode": args.mode, "budget": budget, "not_limit": not_limit,
              "variables": pool.top, "clauses": len(clauses),
              "seconds": perf_counter() - wall0, "cpu_seconds": process_time() - cpu0,
              "stats": stats, "cnf": str(cnf_path), "cnf_sha256": hashlib.sha256(
                  cnf_path.read_bytes()).hexdigest(), "proof": str(proof_path),
              "proof_sha256": hashlib.sha256(proof_path.read_bytes()).hexdigest(),
              "certificate_checked": checked.returncode == 0,
              "checker_output": checked.stdout.strip(), "checker_error": checked.stderr.strip()}
    print(json.dumps(result))
    return 0 if checked.returncode == 0 else 2


if __name__ == "__main__":
    raise SystemExit(main())
