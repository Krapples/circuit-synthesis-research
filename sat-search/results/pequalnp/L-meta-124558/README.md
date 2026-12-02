# L-meta-124558: six-by-six one-hot monotone value target

## Pinned target

The desk target is the matrix encoded by `Nat.testBit 18201213926 (6*i+j)` on
the 36 inputs with exactly one row indicator and one column indicator set.
The rows are `011001`, `111101`, `111000`, `000111`, `001111`, and `000010`.
The circuit basis is fan-in-at-most-two AND/OR, no NOT, with every gate reading
earlier wires and every gate counted. The official desk lists 23 as a known
upper bound. `care-table.txt` records the exact truth values on those 36 points;
all other 12-bit assignments are don't-cares.

## Current evidence

- `candidate-18.json` is an 18-gate circuit. `verify-candidate.py` independently
  checks wire order, gate count, the care table, and every promised assignment.
- Fresh Sol review approved the witness and checked the column neighborhoods.
- A separate fresh Sol review accepted a paper lower bound of 13, using input
  essentiality, a fanout-excess count, and three disjoint induced four-vertex
  paths. This lower bound is not formally verified.
- No exact minimum has been established. The 18-gate witness and 13-gate paper
  floor leave sizes 13 through 17 open.

## Search

`run-bounded.ps1` runs SynSat with proof generation for budgets 13 through 17
in `cegar` mode (default) or with all 36 rows upfront in `full-table` mode. The
`witness17` mode searches only for a size-17 witness without proof logging. Each
mode has an outer PowerShell 300-second cap. The runner deliberately omits
SynSat's `--time-limit`, which is a predicted stopping heuristic rather than a
hard runtime limit. Each mode writes separate stdout and stderr logs; DRUP
artifacts use the `proof.kN` prefix if a proof-mode budget finishes.

The first proof-enabled run used CEGAR; the second encoded all rows upfront.
Both hit the external cap while still on budget 13 and produced no verdict or
certificate. A third all-rows-upfront, witness-only run at exact budget 17 also
timed out at 300 seconds without a verdict. None of these timeouts is an
exclusion.

Solver verdicts remain computational evidence until the final CNFs and proofs
are independently checked and the encoder's completeness for the exact PEqualNP
circuit model is established. The witness also needs an official Lean proof.
