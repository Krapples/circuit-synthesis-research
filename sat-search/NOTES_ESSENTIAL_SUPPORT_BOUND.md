# Essential-input support bound

## Objective and result

Formalize the support-minus-one lower bound in the local exact circuit model, independently of the
upstream `PermInputs.dep_lower_set` proof, and make the result reusable by later synthesis and
PEqualNP work.

**Verified:** `CircuitLemmas.essential_card_le_binaryGateCount` proves that every well-formed
`m`-gate circuit computing `f` has at least `|Ess(f)| - 1` binary gates. In this model,
`binaryGateCount c m` counts AND and OR gates, while NOT gates contribute zero. The corollary
`CircuitLemmas.essential_card_le_sizeLE` shows that if `SizeLE b f k`, then the number of
semantically essential inputs of `f` is at most `k + 1`. The corollary covers both
`Basis.counted` (AND, OR and counted NOT) and `Basis.monotone` (AND and OR). The proof applies to
complete single-output Boolean functions in the repository's exact `Circuit` model. It does not
transfer to a different basis without an explicit model reduction.

For `r` outputs computed by the same circuit,
`CircuitLemmas.essential_outputs_card_le_binaryGateCount` proves that the union of their essential
inputs has cardinality at most `r + binaryGateCount c m`. This covers repeated output wires and
input-wire outputs, providing a reusable support bound for shared multi-output circuits.

The frontier invariant gives a determining input set `T` for every frontier `S` below wire `n+t`,
with `|T| ≤ |S| + binaryGateCount c t`. A backward step removes the current output wire and adds
the gate's actual read set. A binary gate adds at most two wires, so the frontier grows by at most
one; NOT reads only its left operand and its support budget increment is zero. At the singleton
output frontier this gives at most `binaryGateCount c m + 1` relevant inputs. Every essential input
must lie in the determining set because flipping any input outside it preserves the output.

The `+1` is sharp: a zero-gate projection has one essential input, and a chain of `k` AND gates can
depend on `k+1` distinct inputs.

## Prior evidence and baseline

The upstream PEqualNP library already contains `PermInputs.dep_lower_set` with the same support
bound. That proof was previously inspected but not locally recompiled. This work supplies a checked
bridge into `sat-search/lean/CircuitLemmas`; it is a verification and reuse improvement, not a new
mathematical claim.

The reproducible function-support baseline already recorded in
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

The circuit-specific refinement was benchmarked by
[`essential_binary_bound_check.py`](experiments/essential_binary_bound_check.py), which replays
the 100 deterministic corpus construction witnesses and 583 stored verified synthesis witnesses
from [`synthesis_ablation.jsonl`](results/synthesis_ablation.jsonl). The replay re-evaluates each
circuit on its complete or partial truth table, recomputes essential inputs, checks gate metadata,
and compares the binary count with `|Ess(f)| - 1`. It covers 8 families and 683 circuits with zero
violations. Every family has a tight witness. The compact results are in
[`essential_binary_bound_check.json`](results/essential_binary_bound_check.json), with its
reproduction details in [`essential_binary_bound_check.manifest.json`](results/essential_binary_bound_check.manifest.json).

| Family | Cases | Replayed circuits | Tight |
| --- | ---: | ---: | ---: |
| Comparator | 10 | 65 | 23 |
| Generated | 12 | 112 | 51 |
| Graph | 14 | 84 | 34 |
| Hypergraph | 24 | 152 | 21 |
| Partial | 10 | 86 | 26 |
| Random monotone | 10 | 66 | 8 |
| Read-once | 10 | 73 | 73 |
| Threshold | 10 | 45 | 35 |
| **Total** | **100** | **683** | **271** |

All 31 stored NOT-enabled solver witnesses in that sweep used zero NOT gates, so this corpus does
not show a runtime or search-space reduction from the stronger binary-gate accounting. Two of the
100 analytical records omit their support field because the larger analytical pass timed out; the
replay computes support directly from the deterministic corpus labels for those cases. Two
additional controls test the unary accounting directly: a five-NOT chain has one essential input
and zero binary gates, and a three-input circuit with two NOTs and two binary gates is tight.

The replay also checks the multi-output theorem over every set of two and three distinct wires in
each circuit. It covers 89,882 two-wire sets and 619,143 three-wire sets with zero violations; the
minimum slack is one and two, respectively. Tight controls cover two input outputs with no gates,
an AND output paired with an independent third input, and three input outputs with no gates.

## Verification

- `lake build CircuitLemmas` completed successfully (18,274 jobs).
- `lake env lean AxiomsCheck.lean` reports exactly `[propext, Classical.choice, Quot.sound]` for
  all three essential-input theorems.
- The new Lean file contains no `sorry` or `admit`.
- `python -B sat-search/experiments/essential_binary_bound_check.py` replayed all 683 circuits with
  zero single-output and multi-output violations.
- Sol reviewed all three statements, the frontier induction, gate evaluation step and supplied
  verification evidence, and approved the mathematical argument.

## Failed route and remaining obligations

Restriction induction is a poor way to preserve the whole support set: fixing one variable can
collapse the dependence on other variables. For example,
`(b ∧ c) ∨ (s ∧ (a ∨ b))` depends on all four inputs, while either restriction on `s` leaves only
two essential inputs. The direct frontier invariant avoids that loss.

The first benchmark draft required a stored support record for every case and stopped because two
timeout rows omit that metadata; it was corrected to recompute support from the corpus. Next
mathematical target: extend the binary-gate budget to weighted fan-in and gate-cost variants. For
implementation, use the lower bound as an optional SAT preflight and measure its effect on
instances whose witnesses actually use NOT gates. The current dispatcher record covers seven
rectangle/two-literal fixtures, minima zero and one, and 32 tiny direct-enumeration comparisons;
broader families and larger minima remain open. The official PEqualNP desk currently pauses new
units for 1,800 seconds while submitted proofs are merged, so the next live unit remains the top
operational priority when acquisition resumes.
