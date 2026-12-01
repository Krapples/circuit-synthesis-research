# Essential-input support bound

## Objective and result

Formalize the support-minus-one lower bound in the local exact circuit model, independently of the
upstream `PermInputs.dep_lower_set` proof, and make the result reusable by later synthesis and
PEqualNP work.

**Verified:** `CircuitLemmas.essential_card_le_sizeLE` proves that if `SizeLE b f k`, then the
number of semantically essential inputs of `f` is at most `k + 1`. The target covers both
`Basis.counted` (AND, OR and counted NOT) and `Basis.monotone` (AND and OR). The proof applies to
complete single-output Boolean functions in the repository's exact `Circuit` model. It does not
transfer to a different basis without an explicit model reduction.

The sharper circuit-specific statement proved internally is that a frontier `S` below wire `n+t`
has a determining input set `T` with `|T| ≤ |S| + t`. A backward step removes the current output
wire and adds the gate's actual read set. A binary gate adds at most two wires, so the frontier
grows by at most one; NOT reads only its left operand and therefore also fits the same bound.
At the singleton output frontier this gives at most `m+1` relevant inputs for an `m`-gate circuit.
Every essential input must lie in the determining set because flipping any input outside it
preserves the output.

The `+1` is sharp: a zero-gate projection has one essential input, and a chain of `k` AND gates can
depend on `k+1` distinct inputs.

## Prior evidence and baseline

The upstream PEqualNP library already contains `PermInputs.dep_lower_set` with the same support
bound. That proof was previously inspected but not locally recompiled. This work supplies a checked
bridge into `sat-search/lean/CircuitLemmas`; it is a verification and reuse improvement, not a new
mathematical claim.

The reproducible computational baseline already recorded in
[`pequalnp_fanout_check.py`](experiments/pequalnp_fanout_check.py) and
[`pequalnp_fanout_check.out`](logs/pequalnp_fanout_check.out) evaluates support-minus-one across
several families. Its four-input run covers all 65,536 Boolean functions; among 2,374 functions
with exact minima at most five, the combined `max(support−1, L107)` bound has zero soundness
violations. For five- and six-input corpus cases, the same run records support-minus-one values
across hypergraphs, thresholds, comparators, parity, exact-k, graph functions and multiplexers.
Examples include parity-5 (4), exactly-2-of-5 (4), exactly-3-of-6 (5), threshold-6-4 (5),
hypergraph-03 (5) and comparator-02 (4). These values match the theorem's lower bound and the
combined chain never exceeded recorded upper bounds. The existing run was reused rather than
repeating an unchanged experiment. This baseline does not measure runtime improvement; the new
result is a formal theorem.

## Verification

- `lake build CircuitLemmas` completed successfully (18,274 jobs).
- `lake env lean AxiomsCheck.lean` reports exactly `[propext, Classical.choice, Quot.sound]` for
  `essential_card_le_sizeLE`.
- The new Lean file contains no `sorry` or `admit`.
- Sol reviewed the statement, frontier induction, gate evaluation step and supplied verification
  evidence, and approved the mathematical argument.

## Failed route and remaining obligations

Restriction induction is a poor way to preserve the whole support set: fixing one variable can
collapse the dependence on other variables. For example,
`(b ∧ c) ∨ (s ∧ (a ∨ b))` depends on all four inputs, while either restriction on `s` leaves only
two essential inputs. The direct frontier invariant avoids that loss.

Next mathematical target: refine the frontier budget to count only gates that can introduce a new
input dependency, then test weighted fan-in and multi-output variants. On the automation side, the
current dispatcher record covers seven rectangle/two-literal fixtures, minima zero and one, and 32
tiny direct-enumeration comparisons; broader families and larger minima remain open. The official
PEqualNP desk currently pauses new units for 1,800 seconds while submitted proofs are merged, so
the next live unit remains the top operational priority when acquisition resumes.
