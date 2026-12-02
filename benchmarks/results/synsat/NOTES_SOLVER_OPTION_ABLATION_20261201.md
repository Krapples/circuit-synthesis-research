# Signed solver option ablation

## Question and controls

The external feedback proposed enabling existing SAT controls for the signed-reconvergence experiment. This experiment isolates four controls against a fresh run of the current signed-reconvergence profile: blocking literals, DynamicLbd restarts, TieredLbd reduction, and factored mux encoding.

Cases and budgets were fixed before the runs: `hypergraph-14` (n=7,k=6), `comparator-10` (n=8,k=7), and held-out `read-once-02` (n=5,k=4). Seeds were 1 and 2, strict process cap 30 seconds, and runs were serial with alternating baseline/treatment order. Each treatment has six paired runs. The baseline includes signed reconvergence and the committed two-bit operator compression. Percy was not rerun. Every returned SAT witness was independently checked by the existing full-table verifier. UNSAT rows are solver verdicts only, not DRUP certificates.

The serial schedule was chosen for clean paired timings; it leaves other CPU cores idle. Any larger follow-up should parallelize independent pairs while keeping both arms of each pair on one worker and recording concurrency.

## Results at the selected budgets

| Treatment | Hypergraph-14 mean seconds, baseline → treatment | Comparator-10 mean seconds, baseline → treatment | Read-once-02 mean seconds, baseline → treatment | Geometric ratio across six paired target-budget times | Full-search outcome |
|---|---:|---:|---:|---:|---|
| Blocking literals | 3.199 → 1.769 | 8.224 → 3.525 | 0.0084 → 0.0099 | 0.653 | 4 hard runs UNKNOWN, 2 read-once SAT in both arms |
| DynamicLbd | 3.307 → 3.993 | 7.974 → 7.022 | 0.0082 → 0.0080 | 1.013 | Same statuses |
| TieredLbd | 3.353 → 3.302 | 7.344 → 6.577 | 0.0100 → 0.0085 | 0.910 | Same statuses |
| Factored mux | 4.015 → 5.128 | 8.792 → 12.025 | 0.0083 → 0.0108 | 1.310 | Same statuses |

All four treatments preserved the target-budget UNSAT results on both hard targets and SAT results on the held-out control. Full minimum searches timed out on the two hard cases in both arms; therefore none of these runs increased the solved-target count or reduced aggregate full-process time. The selected-budget figures are single-session means over two seeds and three targets; the tiny read-once control influences the all-case geometric ratio, so the per-target values matter more.

Blocking literals produced 2.267 billion blocker hits across the treatment's selected-budget rows and reduced watcher clause fetches from 2.342 billion to 105.8 million across six baseline/treatment cases, about a 95.5% reduction. This confirms the fast path is active. It did not change the full-search timeout outcomes in this experiment.

TieredLbd reduced selected-budget conflicts from 200,406 to 169,168 across the six pairs and was modestly faster on both hard cases. This is the strongest candidate for a broader repeat. DynamicLbd was mixed by target. Factored mux increased selected-budget time on all three targets in this sample, so do not prioritize it without a different workload hypothesis.

## Corrections to the external diagnosis

- The profile already used `--truth-table-ops` and `--symvar`; those were not missing options.
- The cited hypergraph-14 `k=6` values (217,279 clauses, 403,919,622 watcher fetches, 52,069 conflicts, 12 restarts, 85,642 stale entries, zero collections) match the final two-bit signed run.
- The cited comparator-10 values (601,329 clauses, 612,217,709 watcher fetches, 38,528 conflicts, 12 restarts, 59,213 stale entries, zero collections) belong to the earlier factored-clause run, not the final two-bit run. The final two-bit row has 596,894 clauses, 766,822,196 watcher fetches, 48,090 conflicts, 12 restarts, 77,355 stale entries, and zero collections.
- `reduce_increment=300` is the current option default; the feedback's claimed `sqrt(conflicts)` schedule does not describe the implemented TieredLbd algorithm.
- The run's `--cubes 0` disabled cube splitting. The reported zero row reuse follows from cross-budget reuse being disabled.
- The profile's zero baseline blocker hits do not predict the enabled effect; the paired ablation measured that effect directly.
- No 70–85% runtime improvement, 2x–4x solver speedup, or default change is supported by these runs.

## Files and next step

- Runner: `sat-search/experiments/signed_solver_option_ablation.py`.
- Summarizer: `sat-search/experiments/summarize_signed_solver_option_ablation.py`.
- Raw pairs and manifest: [`signed-solver-option-ablation-selected-cap30.jsonl`](synsat_percy_frontend_parity_20261201/signed-solver-option-ablation-selected-cap30.jsonl) and its sibling `.manifest.json`.
- Summary: [`signed-solver-option-ablation-selected-cap30-summary.json`](synsat_percy_frontend_parity_20261201/signed-solver-option-ablation-selected-cap30-summary.json).

Keep the production/default options unchanged. Repeat blocking literals and TieredLbd on additional families and seeds, parallelizing independent pairs within CPU limits, before considering a profile change. Keep the two settings isolated in the follow-up before testing their combination.
