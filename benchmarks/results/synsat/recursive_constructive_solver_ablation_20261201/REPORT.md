# Recursive-constructive solver option pilot

## Question and design

Compare the recursive-constructive SynSat profile (C0) against two single-factor options: blocking literals and TieredLbd clause reduction. The options remain experimental; this pilot does not change defaults.

The selected targets were pinned before treatment runs: graph (`graph-02`, `graph-03`), generated (`generated-10`, `generated-09`), comparator (`comparator-07`, `comparator-09`), and random-monotone (`random-monotone-08`, `random-monotone-04`). Each family contributes a previously solved and an unresolved target. Seeds were 1 and 2. Fixed-budget diagnostics used k = 8, 7, 7, 7, 8, 7, 9, and 7 in that target order. Full runs searched the normal increasing gate-budget sequence. Each subprocess had a 30 s external cap and received no `--time-limit` option.

The common flags are the frozen Percy-like frontend plus `--recursive-constructive`, with `--cubes 0`. C0 leaves solver options at their defaults (blocking literals off; Lbd reduction, increment 300). The other arms add only `--blocking-literals` or `--reduce tiered-lbd --reduce-increment 300`. Each target/seed/mode runs all three arms serially in a rotated order; up to four target blocks run concurrently.

For a fixed diagnostic, `--start k --max k` submits only k. SAT counts as exact-k only when the CLI emitted a SAT budget record at k and the witness has k reachable gates. UNSAT counts as a solver verdict only when the CLI emitted UNSAT at k; it is not an independently checked proof. Witnesses are simulated independently over every truth-table row. The full-search output is a minimum result only as reported by the increasing-budget solver; UNKNOWN after the cap stays open.

## Results

| Stage | Arm | SAT | UNSAT solver verdicts | UNKNOWN/timeouts | Independently checked SAT witnesses |
|---|---|---:|---:|---:|---:|
| Fixed k | C0 | 8 | 8 | 0 | 8 |
| Fixed k | Blocking literals | 8 | 8 | 0 | 8 |
| Fixed k | TieredLbd | 6 | 6 | 4 | 6 |
| Full minimum search | C0 | 8 | 0 | 8 | 8 |
| Full minimum search | Blocking literals | 8 | 0 | 8 | 8 |
| Full minimum search | TieredLbd | 6 | 0 | 10 | 6 |

All 16 C0 and blocking-literal fixed-budget jobs decided at k. TieredLbd timed out on four target/seed pairs. In full search, each arm solved the same eight SAT target/seed cases under C0 and blocking literals; every unresolved target/seed timed out in both. TieredLbd timed out on more cases and produced no additional completion.

The paired geometric-mean elapsed-time ratio (candidate/C0) was 0.713 for blocking literals across all 16 fixed-budget pairs. TieredLbd was 1.771 across the 12 pairs where both arms decided. In full search, blocking literals had ratio 0.605 across the eight jointly completed SAT cases; across all 16 pairs, including capped runs, its ratio was 0.778. TieredLbd's ratio was 1.908 across its six jointly completed SAT cases. Timing includes truth-table file setup. The per-target results are heterogeneous: blocking literals was much faster on `graph-02`, while it was slower on `generated-10`; the pilot is too small to claim broad speedup.

## Solver counters

Counters below are summed from per-budget JSON records. Each budget uses a fresh synthesis encoding/solver; CEGAR rounds within that budget are accumulated by SynSat. Constructive witness budgets naturally report zero SAT counters. Timed-out full runs contribute only completed budget records, so their totals are partial.

| Stage | Arm | Conflicts | Propagations | Watcher clause fetches |
|---|---|---:|---:|---:|
| Fixed k | C0 | 3,528,470 | 289,931,398 | 9,240,087,358 |
| Fixed k | Blocking literals | 4,116,870 | 347,637,790 | 1,692,174,992 |
| Fixed k | TieredLbd | 2,485,980* | 224,970,936* | 9,681,819,110* |
| Full search | C0 | 3,925,632* | 316,084,828* | 9,823,190,058* |
| Full search | Blocking literals | 4,539,854* | 374,489,722* | 1,801,090,336* |
| Full search | TieredLbd | 2,836,620* | 248,657,526* | 10,298,973,684* |

`*` Includes completed per-budget records only; timeouts leave partial totals. Blocking literals reduced watcher fetches by about 82% while increasing conflicts and propagations in this pilot. The runtime signal therefore points to lower watcher-fetch overhead, not a reduction in search effort. TieredLbd did not improve completion or runtime here.

Sampled per-process peak RSS was 31.6 MB or lower. The run used a four-worker cap and had over 35 GB available RAM at launch. The run manifests record the configured cap; process-level active-count instrumentation was added to the runner after these executions, so the exact observed concurrency is not claimed here.

## Disposition

- Keep C0 frozen and leave both options opt-in.
- Do not combine blocking literals with TieredLbd in this pilot; their interaction was not measured.
- The blocking-literal diagnostic and full-search signal is sufficient to justify a held-out, broader repeat, not a default change. Preserve the option for targeted comparison.
- TieredLbd should not receive a broader promotion run from this evidence: it timed out more often, had worse paired timing on jointly completed cases, and added no full-search solutions.
- The experiment targets are development data. `comparator-04` and `random-monotone-10` were reserved as pilot-only follow-up targets, but no 24-target promotion holdout registry was present. No default-promotion claim is made.

## Reproducibility and deviations

Primary artifacts:

- Runner: `sat-search/experiments/recursive_constructive_solver_ablation.py`
- Fixed-budget results: `paired-serial-arms-fixed-seeds1-2-rerun1.jsonl` and its manifest
- Full-search results: `paired-serial-arms-full-seeds1-2-rerun1.jsonl` and its manifest
- Historical solver executable: `sat-search/native/experimental_cdcl/build/Release/synsat_synth_cli.exe` (SHA-256 recorded in each manifest). The maintained source and current build path are `synsat/` and `synsat/build/Release/synsat_synth_cli.exe`; the current build is not asserted to match the historical binary hash.

Two preliminary attempts are retained with their manifests. The first ran arms for the same target concurrently and was stopped after identifying the scheduling flaw. The next used serial arms but treated Windows exit code 15 from an external timeout as a process error and abandoned affected blocks. Both are marked exploratory-only and excluded from all summary calculations. The corrected reruns use serial arms, preserve timeout records as UNKNOWN, and completed all 96 jobs without harness errors.

The runner passed Python bytecode compilation and `--help` invocation. Every SAT circuit in the corrected runs passed independent full-table simulation, gate-count, and output-reachability checks. No UNSAT proof was checked, no Lean theorem was involved, and no solver defaults or C++ implementation files were changed.
