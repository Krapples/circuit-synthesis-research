# SynSat Mathematical Pruning — 2026-11-29

## Changes

Three target-aware reductions are available in the native minimum-search frontend:

- `--prune-output-canalization` removes final-gate fanin selectors for primary inputs that are not canalizing in the target. For a partially specified target, pruning occurs only when each fixed-value cofactor has cared examples with both output values. The output pair domain carries the original unfiltered rank; colex constraints use those ranks, and the edge into a filtered domain uses pairwise rank clauses even when prefix-colex is enabled. This preserves the prior symmetry relation without assuming compressed selector indexes retain their old meaning.
- `--cofactor-reader-caps --reader-subsets N` computes the maximum support lower bound over every assignment to every primary-input subset of size at most `N`, with `N` clamped to the input count. It introduces one reader indicator per gate and subset, then constrains the number of distinct gates reading that subset. The bound is `support - 1`, since a connected two-input output cone with `s` essential inputs needs at least `s-1` gates. An at-most constraint is emitted only if its direct combination encoding stays below 20,000 clauses; skipping an expensive optional constraint does not alter the search result.
- `--essential-input-coverage` requires each input proven essential by the cared truth table to occur in at least one selected fanin. This is implied by the target semantics but can strengthen the current CEGAR abstraction before all rows are present.
- `--signed-paths` introduces exact positive and negative reachability variables for each node. It follows selected fanin edges backward from the output, accounting for each normalized operator's unate polarity and the output phase. If the target has both positive and negative Boolean derivatives for a care-essential input, both path polarities are required.

All options are opt in. The older full no-reapplication rule remains available under its existing minimum-search-only restriction.

## Soundness arguments

### Output canalization

Each normalized gate operator has a controlling value for each operand. If an input feeds the final gate, fixing that primary input to the operand's controlling value makes the final gate, and therefore the output (including free output inversion), constant. If neither cofactor is constant on the cared rows, that input cannot be a final-gate fanin. The implementation checks both cofactors and handles unobserved restrictions conservatively.

### Cofactor reader cap

Fix a set `S` of primary inputs to assignment `alpha`. Each distinct gate that directly reads a member of `S` simplifies to a constant or a wire, with possible complement absorbed by free NOT edges. Removing all such gates leaves a circuit for the restricted target with at most `k - R(S)` gates. If its essential support has size `s`, any two-input circuit requires at least `max(0,s-1)` gates. Therefore for each `alpha`:

`R(S) <= k - L(f restricted to S=alpha)`

and thus:

`R(S) <= k - max_alpha L(f restricted to S=alpha)`.

For partial-care targets, an input is counted in support only when two cared rows differing only in that input have conflicting target values. This is a necessary support lower bound for every completion.

### Essential input coverage

If two cared rows differ only on input `i` and require different outputs, the realized circuit must depend on `i`. Therefore at least one selected gate fanin must read `i`.

### Signed paths

Every normalized operator is unate in each operand. Along an edge, sensitivity polarity is either preserved or reversed; path polarity is the parity of reversing edges, combined with the output phase. If the target has a cared pair with `f(0)=0,f(1)=1`, it has positive sensitivity and cannot be implemented without a positive path from that input to the output. The symmetric argument holds for negative sensitivity. The encoder builds exact OR-of-AND reachability recurrences over selected edges and operator choices, then requires both path polarities for any input exhibiting both sensitivities on cared rows. This remains necessary for every completion of a partial-care function.

These arguments justify the added constraints mathematically. DRAT-trim checks the solver proof against the augmented CNF; that proof does not independently establish the pruning lemmas. The lemmas and their scope are recorded here separately.

## Correctness checks

`test_synthesis_frontend.py` exhausts all 16 two-input functions under each reduction, including signed paths, and compares the exact minimum gate count with the reference expectation. It also compares pruned and unpruned searches on three partial-care instances and independently evaluates every returned witness. The full solver regression suite passes (11 tests).

For `0x887939a6`, the reader-capped k=7 run produced a 630-variable, 13,085-clause CNF and a DRUP proof. DRAT-trim printed `s VERIFIED` (4.51 seconds). This verifies UNSAT for that augmented CNF, conditional on the reader-cap lemma above.

## Percy comparison and ablation results

Concurrent single runs on five-input `0x887939a6`, budget 7, used Percy CEGAR + Satoko as the baseline, 60-second caps and a 10-second peer grace. Percy took about 2.1 seconds. SynSat's no-new-pruning reference took 4.43 seconds in the earlier k=7 run.

| SynSat mode | Time | Conflicts | Result |
|---|---:|---:|---|
| Cofactor reader caps for subsets up to 2 | 3.19 s | 75,185 | UNSAT |
| Output canalization selector pruning | 7.37 s | 157,520 | UNSAT |
| Both reductions together | 6.53 s | 135,742 | UNSAT |

The reader-cap run improved on the prior SynSat reference in this sample, while output pruning and the combination were slower. The runs used different CEGAR row histories and ran beside Percy; these are preliminary, target-specific results. Percy remained faster in every case. Keep the options experimental and disabled by default.

The original run recorded machine data and logs under `sat-search/results/synsat_backend_diagnostic_20261128/`, with target names `random-5101-0-reader-prune-k7`, `random-5101-0-output-filtered-k7`, and `random-5101-0-combined-filtered-k7`. It recorded the proof pair at `sat-search/results/synsat_native_optimization_20261129/reader_caps_n5_k7.k7.{cnf,drup}`. Neither source directory nor proof pair is present in this checkout. The timing values and prior DRAT-trim verdict are retained as historical report evidence, but the raw run and certificate cannot be replayed here; no substitute run is claimed.

## Limits and next work

This does not yet implement target-dependent single-reader restrictions, explicit excess propagation, semantic equivalence blocking, certified local replacement libraries, functional cut capacity, residual frontier complexity, or symmetry-group canonicalization. The direct output-selector reduction can perturb VSIDS ordering; its measured slowdown suggests testing it with branch-role preferences or without other encoding changes before drawing a broader conclusion. Reader-cap and signed-path runtime should be checked on a held-out set and on identical CNFs before promotion. All new reductions remain opt in; only the reader-cap k=7 UNSAT proof was independently DRAT-trim checked in this experiment.
