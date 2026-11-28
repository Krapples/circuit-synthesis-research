# Equal-degree region-order symmetry

**Task:** L18065, research mode
**Status:** Opt-in experiment; computationally tested; no Lean proof
**Scope:** Complete monotone targets, lazy local-intersection encoding, binary AND/OR gates. The rule is considered only when all primary pairs are incompatible and the primary count equals the number of regions. It is disabled with provider, port, capacity, or affine bounds.

## Mathematical claim

When every region owns exactly one distinct primary, its label can serve as a color on the dependency DAG. Within a contiguous block of equal reader degree, and within any further partition forced by position-dependent singleton-prefix cuts, choose the lexicographically least topological order by primary color. Region zero, the output, remains fixed.

For positions `i > j` in one movable block, if the primary at `i` is larger than the primary at `j`, then `j` must be unavailable when `i` is selected. It is unavailable exactly when one of its providers lies in `(j, i]`. The encoder adds the necessary clause

```text
¬primary(i, a) ∨ ¬primary(j, b)
  ∨ provider-port-to(j, s) for some j < s ≤ i
```

for every `a > b`. The clauses characterize the greedy lexicographically least linear extension: if a lower-colored region were already available, selecting the higher-colored one first would contradict minimality. The full encoding can retain a representative only when its other constraints are invariant under this relabeling.

Singleton-prefix cofactor clauses privilege prefixes of region positions. The movable blocks therefore split at every boundary `region_count - popcount(fixed_mask)`, in addition to reader-degree changes. Static coexistence and closed-set crossing clauses are invariant under these block-preserving permutations.

## Interaction with input symmetry

The existing input-automorphism clauses order some primary labels by region index. Stacking the region-order clauses on top of those constraints can make a feasible target appear infeasible: on `hypergraph-21`, the first version returned `UNSAT` despite the baseline producing a checked 8-gate decomposition. The conflict is between two independent symmetry breakers, not a target lower bound.

Canonical mode now omits those input-automorphism ordering clauses. This only removes symmetry-breaking restrictions; the default path keeps them. The mode is also rejected when provider, port, capacity, or affine bounds are active, since their interaction with region relabeling has not been established. Luna's full-formula review found no other concrete position-sensitive clause in the enabled path, but end-to-end preservation remains open beyond the checked cases.

## Checks and measurements

The exhaustive checker at [region_order_symmetry_check.py](../../experiments/region_order_symmetry_check.py) checks the canonical-order criterion and generated clauses on small provider DAGs, including prefix-position invariance:

| Check | Exhaustive scope | Result |
| --- | --- | --- |
| Uniform degree 2 | 1–4 non-output regions; 1, 6, 108, and 4,320 colored layouts | Passed |
| Mixed degrees | Reader pattern `(3,2,2)`; 432 assignments | Passed |
| Generated clauses | Degree-2 and mixed-degree 3-region layouts; 432 assignments each | Passed |
| Prefix-preserving block | Four degree-2 regions, synthetic cuts of sizes 2 and 3; 21,600 assignments | Passed; all tested prefix-cut truth values were invariant |

One-at-a-time MapleChrono screens used a 3-second per-call timer. The comparator runs used the same no-input-symmetry setting, the same 39 checked cofactor exclusions, and the same 4,201 closed-set clauses:

| Target/configuration | CNF variables / clauses | Encode / solver init | Solver time | Conflicts / decisions / propagations | Result |
| --- | ---: | ---: | ---: | --- | --- |
| Comparator-05, no region-order rule | 76,995 / 234,936 | 0.300 / 0.366 s | 3.032 s | 1,966 / 182,840 / 7.78M | UNKNOWN |
| Comparator-05, canonical region order | 76,995 / 235,104 | 0.304 / 0.373 s | 3.030 s | 2,086 / 170,835 / 8.50M | UNKNOWN |
| Hypergraph-21, no region-order rule | 2,183 / 6,569 | 0.006 / 0.008 s | 0.117 s | 3,036 / 41,734 / 0.75M | SAT, 8 gates |
| Hypergraph-21, canonical region order | 2,183 / 6,629 | 0.006 / 0.004 s | 0.236 s | 4,743 / 71,912 / 1.25M | SAT, 8 gates |

The hypergraph canonical run's decoded regional circuit passed the existing exact gate-count and full truth-table checks. It was about twice as slow as the matched no-input-symmetry baseline on this one control. Comparator-05 remains `UNKNOWN`; the clause addition lowered decisions in this single cap but increased propagations and conflicts. These measurements show no reliable speedup, so the option remains off by default and is not a reason to extend the hard comparator run.

For the comparator, cProfile still puts about 3.03 seconds in the MapleChrono solve call. Encoding and solver setup remain around 0.30 and 0.37 seconds, respectively; the region-order stage itself takes under 1 ms. Peak process memory was about 95.8 MB in both configurations. The requested 1,000-conflict budget can overshoot in this solver, so the wall and timer limits remain necessary.

The initial run that kept input-automorphism clauses active is retained in the raw logs as a failed approach; do not use its `UNSAT` verdict. The corrected mode explicitly disables that interaction and the verified control returned `SAT`.

## Quick input-symmetry ablation

A follow-up matched pair reran `hypergraph-21`, budget 8, with the region-order rule off. Both SAT witnesses passed the existing full truth-table and gate-count checks. The only changed option was whether to include the target's input-automorphism ordering clauses.

| Configuration | Clauses | Encoding | Solver init | SAT calls | Worker elapsed | Conflicts / decisions / propagations | Result |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| Default input symmetry | 6,589 | 0.0045 s | 0.0063 s | 0.0092 s | 0.0529 s | 314 / 3,820 / 81,497 | SAT, 8 gates |
| Input symmetry disabled | 6,569 | 0.0054 s | 0.0056 s | 0.0907 s | 0.1356 s | 3,036 / 41,734 / 747,805 | SAT, 8 gates |

The default clauses added only 20 clauses and reduced solver time by about 9.8 times on this instance. Worker elapsed time includes decomposition, encoding, solver calls, and witness checking, but not process startup. This is one small target and one matched pair, so it does not establish a general speedup. It does support keeping input symmetry enabled by default. The per-stage JSONL records are `profile-hypergraph21-input-symmetry-on.jsonl` and `profile-hypergraph21-input-symmetry-off.jsonl` in `sat-search/logs/l18065/`; the compact metrics are in [quick-hypergraph21-symmetry-ablation.json](quick-hypergraph21-symmetry-ablation.json).

## Reproduction

From the repository root:

```powershell
python -B sat-search/experiments/region_order_symmetry_check.py
python -B sat-search/results/l18065/compare_complete.py hypergraph-21 8 `
  --preflight --preflight-only --max-excess 6 --max-cells 600 `
  --lazy --static-coexistence --no-input-symmetry-breaking `
  --conflicts 10000 --solve-seconds 3 --solver maplechrono --wall 15
python -B sat-search/results/l18065/compare_complete.py comparator-05 14 `
  --preflight --preflight-only --max-excess 7 --max-cells 600 `
  --lazy --static-coexistence --prefix-oracle --closed-sets `
  --prefix-evidence sat-search/results/l18065/singleton-prefix-cofactors.json `
  --no-input-symmetry-breaking --canonical-region-order `
  --conflicts 1000 --solve-seconds 3 --solver maplechrono --wall 15
```

Full JSONL and cProfile artifacts are under `sat-search/logs/l18065/`, with `region-order` in the filenames. No Lean or axiom audit was run. The next useful direction is to derive symmetry breaking from the combined certificate-input and region incidence structure, so independent symmetry breakers do not interfere and the group can be measured before clauses are added.
