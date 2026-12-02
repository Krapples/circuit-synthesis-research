# L-meta-124788: six-by-six one-hot table with at most one NOT

## Pinned target

The desk asks for the least size of a fan-in-two AND/OR/NOT circuit that
matches `Nat.testBit 5760582255 (6*i+j)` on the 36 one-hot row/column inputs,
with at most one NOT gate total. The row strings list bits in increasing
column-index order: `111101`, `100100`, `000111`, `011010`, `111010`, `101000`.
All other 12-bit assignments are don't-cares. The desk supplies an upper bound
of 22 gates.

## Current witness

`candidate-19-zero-not.json` is a 19-gate AND/OR circuit. A second 19-gate
construction, `candidate-19-one-not.json`, computes the union of five zero
rectangles and applies one final NOT. `candidate-21.json` retains the earlier
zero-NOT construction. `verify-candidate.py` checks that the decimal function
ID matches the matrix, the care file contains exactly the 36 prescribed
assignments, every gate reads earlier wires, the NOT budget is met, and every
output agrees on all promised pairs.

## Lower-bound work

The native SynSat `--bound-only` run reported a read-set lower bound of 9. It is
only a floor. A first exact-size-20 free-complement witness search was stopped
when the 19-gate constructions made it unable to improve the upper bound; it
produced no verdict.

The `truth_table_operators` encoding is a four-operation normalized basis:
AND, `a AND NOT b`, `NOT a AND b`, and OR. It is not the full set of eight
zero-preserving binary operations. `care-table-13input-relaxed.txt` adds an
input `z` and sets `z=1` on every cared row. This basis can represent every
original gate on those rows: AND and OR map directly; NOT of `x` maps to
`NOT x AND z`; a unary identity maps to `x AND z`; and nullary true/false map
to `a OR z` / `a AND NOT z` for any original input `a`. Each uses distinct
fanins because `z` is a new input. Repeated-input gates reduce to the
corresponding unary or constant case. After trimming to the output cone, the
circuit can be padded to exactly 18 gates by appending `y AND z`, preserving
the cared output and ensuring every earlier gate feeds a later gate.

The lifted care-table audit confirms exactly 36 distinct one-hot input pairs,
each with `z=1` and the required output bit. The exact-size-18 proof attempt
reached its external 300-second cap without a solver verdict, DRUP certificate,
CNF, or proof artifact; the lower-bound conclusion therefore remains open. The
transfer still requires a clause audit of all unconditional constraints and a
checked certificate tied to the exact-size-18 CNF.
The exact command, source revision, exit code, and unknown solver stage are
recorded in `exact18-run.json`.

SynSat reports a read-set floor of 9 on this relaxed instance. The proof-enabled
run in `run-relaxed-proof.ps1` searches from 9 through 18, loads all care rows
upfront, and omits the predicted-time heuristic; an equal-cap CEGAR run also
produced no verdict or certificate. The focused exact-size-18 configuration is
in `run-relaxed-exact18.ps1`. Any proof remains open until the run completes,
the DRUP artifacts are checked, and every active clause is shown compatible
with the circuit-to-18-gate mapping.
