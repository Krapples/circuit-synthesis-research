"""Turn a circuit found by any SAT search into the Lean proof file for a pequalnp desk step.

The step statement is read from a desk gaps snapshot (or passed with --statement); the shapes are
those parsed by template_synth.parse (RepSizeAtMost rectangles, two-lit FanInTwo/Monotone2, and
Represents inside an existential). The circuit is re-simulated in Python with the Lean semantics of
PEqualNP.CircuitLowerBounds (missing wire reads false, NOT of no input is true, AND of none is true)
on every row the statement quantifies over, and its gate kinds, fan-in and size are checked, before
any file is written.

Circuit formats (gate j writes wire n + j; output defaults to the last gate):
  --gates "OR(1,2), NOT(7), AND(0,8)"            text as in desk sketches
  --gates '[[1,10,11],[0,2,18]]'                 rep-sat.py records: [op, left, right], 0=AND 1=OR 2=NOT
  --gates '[["or",[1,2]],["not",[7]]]'           template_synth tuples
  --record file.jsonl                             first SAT record with "gates" (and "output")
  --multi-output --record file.jsonl              native multi-output SAT witness
  --multi-output --record file.jsonl --eliminate SOLVER
                                                   search for a smaller equivalent local circuit
  --multi-output --record file.jsonl --rewrite-with replacement.jsonl
                                                   check a proposed smaller equivalent circuit

Usage:
  python desk_lean_emit.py --gaps gaps.json --id L-meta-21782 --gates "OR(0,4), ..." [--output 17] \
      [--out lean/PEqualNP/Outside/L_meta_21782.lean]
Without --out the file is printed. Exit status 1 and no file if the circuit is wrong.
"""
import argparse, json, re, sys
import subprocess
from pathlib import Path

OPS = {0: 'and', 1: 'or', 2: 'not', 'and': 'and', 'or': 'or', 'not': 'not'}


def parse_gates(text):
    text = text.strip()
    if text.startswith('['):
        out = []
        for g in json.loads(text):
            if isinstance(g[0], str) and isinstance(g[1], list):
                out.append((OPS[g[0].lower()], list(g[1])))
            else:
                op = OPS[g[0]]
                out.append((op, [g[1]] if op == 'not' else list(g[1:3])))
        return out
    out = []
    for op, args in re.findall(r'(AND|OR|NOT)\s*\(([^)]*)\)', text, re.I):
        out.append((op.lower(), [int(a) for a in args.split(',') if a.strip()]))
    if not out:
        raise SystemExit('no gates parsed from: %r' % text[:80])
    return out


def check(spec, gates, out):
    """Return a list of problems (empty if the circuit proves the statement)."""
    from template_synth import simulate

    bad = []
    if len(gates) > spec['size']:
        bad.append('%d gates > budget %d' % (len(gates), spec['size']))
    for j, (op, ins) in enumerate(gates):
        if op == 'not' and not spec['general']:
            bad.append('gate %d is NOT but the statement is monotone' % j)
        if len(ins) > 2:
            bad.append('gate %d reads %d wires' % (j, len(ins)))
    for bits, t in spec['rows']:
        if simulate(spec['n'], gates, out, bits) != t:
            bad.append('wrong on input %s (want %d)' % (''.join(map(str, bits)), t))
            break
    return bad


MULTI_LEAN = """import Lean

namespace MultiOutputWitness

def readWire (values : Array Bool) (wire : Int) : Bool :=
  let value := values[wire.natAbs - 1]?.getD false
  if wire < 0 then !value else value

def wireOK (count : Nat) (counted : Bool) (wire : Int) : Bool :=
  decide (wire ≠ 0 ∧ wire.natAbs ≤ count ∧ (counted = false ∨ -1 ≤ wire))

def gatesOK : Nat → Bool → List (Int × Int) → Bool
  | _, _, [] => true
  | count, counted, (left, right) :: rest =>
    wireOK count counted left &&
      (if right = 0 then counted else wireOK count counted right) &&
      gatesOK (count + 1) counted rest

def eval (n row : Nat) (gates : List (Int × Int)) (outputs : List Int) : List Bool :=
  let base := #[false] ++ (List.range n |>.map (Nat.testBit row)).toArray
  let values := gates.foldl (fun values (left, right) =>
    let a := readWire values left
    values.push (if right = 0 then !a else a && readWire values right)) base
  outputs.map (readWire values)

def agreesOnRow (row : Nat) (actual : List Bool) (targets : List (Nat × Nat)) : Bool :=
  actual.length == targets.length && (actual.zip targets).all fun (value, truth, care) =>
    !care.testBit row || value == truth.testBit row

end MultiOutputWitness
"""


def native_tables(record):
    """Validate a native witness and return its complete output truth tables."""
    n, basis = record['n'], record['basis']
    gates, outputs, targets = record['gates'], record['outputs'], record['targets']
    if type(n) is not int or not 0 <= n <= 6 or basis not in ('free-complement', 'counted-not'):
        raise ValueError('invalid native witness inputs or basis')
    if not targets or len(targets) != len(outputs) or len(gates) != record['steps']:
        raise ValueError('inconsistent native witness dimensions')
    rows = 1 << n
    target_bits = [(int(truth, 16), int(care, 16)) for truth, care in targets]
    if any(not (0 <= truth < (1 << rows) and 0 <= care < (1 << rows))
           for truth, care in target_bits):
        raise ValueError('target bits are outside the native witness input range')
    counted = basis == 'counted-not'

    def wire_ok(wire, count):
        return (type(wire) is int and 1 <= abs(wire) <= count
                and (not counted or wire >= -1))

    for i, (left, right) in enumerate(gates, n + 1):
        if not wire_ok(left, i) or type(right) is not int or (
                not (counted and right == 0) and not wire_ok(right, i)):
            raise ValueError(f'invalid gate fanin at wire {i + 1}')
    if not all(wire_ok(wire, n + 1 + len(gates)) for wire in outputs):
        raise ValueError('invalid output wire')

    tables = [0] * len(outputs)
    for row in range(rows):
        values = [False] + [bool((row >> axis) & 1) for axis in range(n)]

        def read(wire):
            return values[abs(wire) - 1] ^ (wire < 0)

        for left, right in gates:
            values.append(read(left) and read(right) if right else not read(left))
        for i, (wire, (truth, care)) in enumerate(zip(outputs, target_bits)):
            actual = read(wire)
            tables[i] |= int(actual) << row
            if (care >> row) & 1 and actual != bool((truth >> row) & 1):
                raise ValueError(f'incorrect output {i} on row {row}')
    return tables, target_bits


def multi_namespace(name):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_-]*', name):
        raise ValueError('invalid multi-output theorem name')
    return 'multi_' + name.replace('-', '_')


def multi_lean_file(name, record):
    """Check native witness structure and simulate independently before emitting Lean."""
    _, target_bits = native_tables(record)
    n = record['n']
    counted = record['basis'] == 'counted-not'
    gates, outputs = record['gates'], record['outputs']
    gate_text = ', '.join(f'({left}, {right})' for left, right in gates)
    output_text = ', '.join(map(str, outputs))
    target_text = ', '.join(f'({truth}, {care})' for truth, care in target_bits)
    prefix = multi_namespace(name)
    return MULTI_LEAN + f"""
namespace {prefix}

def gates : List (Int × Int) := [{gate_text}]
def outputs : List Int := [{output_text}]
def targets : List (Nat × Nat) := [{target_text}]

theorem witness :
    gates.length = {len(gates)} ∧
    MultiOutputWitness.gatesOK {n + 1} {str(counted).lower()} gates = true ∧
    (outputs.all (MultiOutputWitness.wireOK {n + 1 + len(gates)} {str(counted).lower()})) = true ∧
    ∀ row : Fin {1 << n},
      MultiOutputWitness.agreesOnRow row.val (MultiOutputWitness.eval {n} row.val gates outputs) targets = true := by
  decide +kernel

end {prefix}
"""


def read_multi_record(path):
    with open(path, encoding='utf-8-sig') as stream:
        for line in stream:
            if line.strip():
                record = json.loads(line)
                if record.get('final') == 'SAT' and 'outputs' in record:
                    return record
    raise ValueError('no native multi-output SAT witness in record')


def find_replacement(solver, original, tables, timeout):
    n = original['n']
    if not original['gates']:
        raise ValueError('a circuit with zero gates cannot shrink')
    command = [str(solver.resolve()), '--multi-output', '--n', str(n), '--basis',
               original['basis'], '--max', str(len(original['gates']) - 1)]
    for truth in tables:
        command.extend(('--target', f'{truth:x}'))
    result = subprocess.run(command, text=True, capture_output=True, timeout=timeout)
    if result.returncode:
        raise ValueError(f'native solver exited {result.returncode}: {result.stderr.strip()}')
    record = json.loads(result.stdout)
    if record.get('final') != 'SAT':
        raise ValueError(f'rewrite search ended with {record.get("final")} at the smaller budget')
    return record


def rewrite_lean_file(name, original, replacement):
    n = original['n']
    basis = original['basis']
    if n != replacement['n'] or basis != replacement['basis']:
        raise ValueError('replacement must use the original input count and basis')
    ours, _ = native_tables(original)
    theirs, _ = native_tables(replacement)
    if len(ours) != len(theirs):
        raise ValueError('replacement changed the output interface')
    for i, (before, after) in enumerate(zip(ours, theirs)):
        difference = before ^ after
        if difference:
            row = (difference & -difference).bit_length() - 1
            raise ValueError(f'counterexample at output {i}, row {row}, '
                             f'original {(before >> row) & 1}, replacement {(after >> row) & 1}')
    if len(replacement['gates']) >= len(original['gates']):
        raise ValueError('replacement does not reduce the gate count')

    prefix = multi_namespace(name)
    result = MULTI_LEAN + f'\nnamespace {prefix}\n'
    for tag, model in (('original', original), ('replacement', replacement)):
        gates = ', '.join(f'({left}, {right})' for left, right in model['gates'])
        outputs = ', '.join(map(str, model['outputs']))
        result += f'\ndef {tag}Gates : List (Int × Int) := [{gates}]\n'
        result += f'def {tag}Outputs : List Int := [{outputs}]\n'
    counted = str(basis == 'counted-not').lower()
    return result + f"""
open MultiOutputWitness

theorem rewrite :
    replacementGates.length < originalGates.length ∧
    gatesOK {n + 1} {counted} originalGates = true ∧
    gatesOK {n + 1} {counted} replacementGates = true ∧
    (originalOutputs.all (wireOK {n + 1 + len(original['gates'])} {counted})) = true ∧
    (replacementOutputs.all (wireOK {n + 1 + len(replacement['gates'])} {counted})) = true ∧
    ∀ row : Fin {1 << n},
      eval {n} row.val originalGates originalOutputs =
        eval {n} row.val replacementGates replacementOutputs := by
  decide +kernel

end {prefix}
"""


def emit_multi(args, parser):
    if not args.record or args.output is not None or args.statement or args.gaps:
        parser.error('--multi-output requires --record and takes targets from that record')
    try:
        record = read_multi_record(args.record)
        if args.eliminate:
            tables, _ = native_tables(record)
            replacement = find_replacement(args.eliminate, record, tables, args.timeout)
            text = rewrite_lean_file(args.id, record, replacement)
        elif args.rewrite_with:
            text = rewrite_lean_file(args.id, record, read_multi_record(args.rewrite_with))
        else:
            text = multi_lean_file(args.id, record)
    except (KeyError, ValueError, TypeError, OSError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f'REFUSED {args.id}: {error}\n')
    if args.out:
        Path(args.out).write_text(text, encoding='utf-8', newline='\n')
    else:
        sys.stdout.write(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--gaps')
    ap.add_argument('--id', required=True)
    ap.add_argument('--statement', help='statement text if no gaps file')
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--gates')
    g.add_argument('--record')
    ap.add_argument('--output', type=int)
    ap.add_argument('--multi-output', action='store_true')
    rewrite = ap.add_mutually_exclusive_group()
    rewrite.add_argument('--eliminate', type=Path, metavar='SOLVER',
                         help='find a smaller network with the native multi-output solver')
    rewrite.add_argument('--rewrite-with', metavar='RECORD',
                         help='check a proposed replacement or print a counterexample')
    ap.add_argument('--timeout', type=float, default=30, help='limit rewrite search in seconds')
    ap.add_argument('--out')
    a = ap.parse_args()
    if (a.eliminate or a.rewrite_with) and not a.multi_output:
        ap.error('rewrite options require --multi-output')
    if a.timeout <= 0:
        ap.error('--timeout must be positive')
    if a.multi_output:
        emit_multi(a, ap)
        return

    from template_synth import parse, lean_file

    if a.statement:
        gap = {'id': a.id, 'statement': a.statement}
    else:
        gaps = json.load(open(a.gaps, encoding='utf-8'))['gaps']
        gap = next((x for x in gaps if x['id'] == a.id), None)
        if gap is None:
            raise SystemExit('step %s not in %s' % (a.id, a.gaps))
    gap = dict(gap, module='PEqualNP.Outside.' + a.id.replace('-', '_'))
    spec = parse(gap['statement'])
    if spec is None:
        raise SystemExit('statement shape not handled: ' + gap['statement'][:160])

    out = a.output
    if a.record:
        rec = next(r for r in map(json.loads, open(a.record, encoding='utf-8')) if r.get('gates'))
        gates = parse_gates(json.dumps(rec['gates']))
        out = rec.get('output', out)
    else:
        gates = parse_gates(a.gates)
    if out is None:
        out = spec['n'] + len(gates) - 1
    bad = check(spec, gates, out)
    if bad:
        print('REFUSED %s: %s' % (a.id, '; '.join(bad)), file=sys.stderr)
        sys.exit(1)
    text = lean_file(gap, gates, out, spec['general'])
    if a.out:
        with open(a.out, 'w', encoding='utf-8', newline='\n') as f:
            f.write(text)
        print('checked %d gates on %d rows; wrote %s' % (len(gates), len(spec['rows']), a.out), file=sys.stderr)
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main()
