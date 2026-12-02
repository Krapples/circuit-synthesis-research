# L-meta-124788: six-by-six one-hot table with at most one NOT

## Pinned target

The desk asks for the least size of a fan-in-two AND/OR/NOT circuit that
matches `Nat.testBit 5760582255 (6*i+j)` on the 36 one-hot row/column inputs,
with at most one NOT gate total. The row strings list bits in increasing
column-index order: `111101`, `100100`, `000111`, `011010`, `111010`, `101000`.
All other 12-bit assignments are don't-cares. The desk supplies an upper bound
of 22 gates.

## Current witness

`candidate-18-one-not.json` is an 18-gate construction. Its output is the OR
of five row-column terms, with the single NOT inside the final term
`r0 AND NOT c4`. `oneNotUpper18` in `Upper.lean` formally proves fan-in two,
`ReadsBack 12`, at most one NOT, size at most 18, and exact agreement on all 36
promised inputs. Its axiom audit reports only `propext`, `Classical.choice`,
and `Quot.sound`.

`candidate-19-zero-not.json` is a 19-gate AND/OR circuit. A second 19-gate
construction, `candidate-19-one-not.json`, computes the union of five zero
rectangles and applies one final NOT. `candidate-21.json` retains the earlier
zero-NOT construction. `verify-candidate.py` checks that the decimal function
ID matches the matrix, the care file contains exactly the 36 prescribed
assignments, every gate reads earlier wires, the NOT budget is met, and every
output agrees on all promised pairs. The current upper bound is 18; the exact
minimum remains open.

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
each with `z=1` and the required output bit. The historical exact-size-18 proof attempt
reached its external 300-second cap without a solver verdict, DRUP certificate,
CNF, or proof artifact; the lower-bound conclusion therefore remains open. The
transfer still requires a clause audit of all unconditional constraints and a
checked certificate tied to the exact-size-18 CNF. Because an 18-gate witness
is now known, the remaining lower-bound target is to exclude circuits of size
at most 17.
The exact command, source revision, exit code, and unknown solver stage are
recorded in `exact18-run.json`.

SynSat reports a read-set floor of 9 on this relaxed instance. The proof-enabled
run in `run-relaxed-proof.ps1` searches from 9 through 18, loads all care rows
upfront, and omits the predicted-time heuristic; an equal-cap CEGAR run also
produced no verdict or certificate. The focused exact-size-18 configuration is
in `run-relaxed-exact18.ps1`. Any proof remains open until the run completes,
the DRUP artifacts are checked, and every active clause is shown compatible
with the circuit-to-18-gate mapping.

## Direct counted-NOT search

`counted_not_sat.py` builds a PySAT CNF for the exact AND/OR/NOT basis with a
global NOT cap and exports DRUP on UNSAT. Its `--solver` argument is now
required: MapleChrono is a historical starting point for the legacy
`cube_search.py` PySAT backend, not a measured winner for this target or a
recommendation among the SynSat and Percy synthesis engines.

The first live-gate draft incorrectly required every primary input to be read.
That is incomplete for this partial one-hot promise: an omitted row selector
can be reconstructed from the other row selectors using NOT. Fresh Sol review
rejected that completeness assumption. The corrected `live` mode leaves input
use unrestricted, fixes the output to the final gate, and requires each earlier
gate to feed a later gate. Acyclicity then puts every gate in the output cone.
Running this mode separately for gate counts 1 through 17 covers every
normalized circuit of at most 17 gates; the zero-gate case is directly
excluded because the target is nonconstant and matches none of the 12 input
selectors on the 36 cared rows. The `at-most` mode instead uses 17 slots and a
one-hot output selector over primary inputs and gate outputs.

The corrected encodings pass two plumbing controls: a pinned 18-gate candidate
is SAT in `live` mode (0.039 s), and a zero-gate AND truth-table smoke CNF is
UNSAT with its DRUP checked by `synsat_drup_check.exe`. These controls do not
establish any lower bound. Three unpinned budget-17 probes—at-most with
MapleChrono, live with MapleChrono, and live with MapleCM—were interrupted
without a verdict or certificate. The MapleChrono at-most CNF has 3,752
variables / 61,753 clauses; the shared live CNF has 3,695 variables / 60,677
clauses. The live CNF SHA-256 is
`3b7fc6d77d2f282fd6667c0278a7205be5a6e7471e2acefc59750b7e0b9614d2` for
both backends. No gate budget is excluded by these runs.
