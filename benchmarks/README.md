# Benchmark registry

This page indexes the main reproducible solver and synthesis profiles. Treat counts and timings as
scope-qualified experimental evidence: process-time totals are not elapsed wall time, timeouts
leave targets open, and a solver UNSAT status does not become a checked lower bound unless the
exact encoding and certificate are verified. Result directories preserve the artifacts available
for each run; consult their manifests and READMEs for exact coverage.

## Cross-engine comparisons

| Workload | SynSat | Percy CEGAR + Satoko | Scope and limit |
| --- | --- | --- | --- |
| NPN4 | 160/165 witnesses; 940.383 s aggregate process time | 149/165; 1439.163 s | 165 complete-function free-NOT AIG targets; strict 60 s SynSat cap and Percy 60 s internal cap plus cleanup grace. |
| NPN4 full, cubes off | 192/220 witnesses; 2596.44 s aggregate process time | 177/220; 3360.52 s | All 220 nontrivial complete four-input NPN classes; one seed, 60 s cap; independently simulated witnesses; no SAT proof logs. |
| NPN4 full, pre-adaptive auto cubes | 216/220 witnesses; 886.36 s | 176/220; 3403.61 s | Same 220-class protocol and then-default six depth-2 cube workers. One seed; up to 48 SynSat threads across eight target jobs versus single-threaded Percy; not core-normalized. |
| N5/N6 | 5/10; 335.224 s | 5/10; 373.500 s | 10 complete-function free-NOT AIG targets; same cap policy. No solve-count difference. |
| N5–N8 table-file corpus | 40/72; 1091.565 s | 41/72; 1048.495 s | 72 complete-function free-NOT AIG targets; 30 s algorithm cap, with Percy wrapper cleanup grace. The comparison is close and favors Percy on this corpus. |

SAT witnesses in the NPN4 and N5/N6 comparison were independently simulated. Budget UNSAT
statuses in these sweeps are not DRUP-certified. Aggregate times are sums of per-target process
times, not machine elapsed time. The measured profiles support using SynSat as the first
baseline on the NPN4 and N5/N6 workloads; they do not imply universal superiority. Choose the
engine and backend for new families with the matched-pilot procedure in
[`SEARCH_WORKFLOW.md`](../sat-search/workflow/SEARCH_WORKFLOW.md#choose-the-synthesis-engine-before-its-sat-backend).

The all-220 NPN4 profiles are a separate one-seed screen and do not replace the frozen 165-class
comparison above. Returned circuits were independently re-simulated, but budget UNSAT outcomes
have no retained DRUP/LRAT certificates, so minimum claims remain computationally tested. The
auto-cube run predates the later 6/16-worker schedule and is not evidence for that schedule's
full-suite effect. The recorded logs are retained with each result directory.

Primary artifacts:

- [NPN4 and N5/N6 summary](results/synsat/synsat_percy_frontend_parity_20261201/benchmark-summary-strict60.json)
- [N5–N8 summary](results/synsat/synsat_percy_frontend_parity_20261201/benchmark-summary-n5n8-tablefile-cap30.json)
- [Detailed comparison and limitations](results/synsat/NOTES_PERCY_FRONTEND_GAP.md)
- [Result-file and certificate provenance](results/synsat/LEGACY_MIGRATIONS.md) and the
  [DRUP compression manifest](results/synsat/synsat_percy_frontend_parity_20261201/certificate_compression_manifest.json)

## SynSat profile and ablation records

| Record | Main observation | Limitation |
| --- | --- | --- |
| [Free-NOT AIG development screen](results/synsat/synsat_aig_dev_20261128/README.md) | SynSat completed 6/9 M-budget witness queries for LBD and 7/9 for size-based deletion; MapleChrono completed 3/9 M−1 UNSAT queries. | Development screen on three previously difficult NPN4 targets. All 27 SynSat M−1 queries remained open; none supplied a new SynSat UNSAT certificate. |
| [Recursive constructive suite](results/synsat/synsat_percy_frontend_parity_20261201/benchmark-summary-n5n8-tablefile-cap30.json) | On the 72-target N5–N8 set, recursive constructive synthesis returned 42 checked witnesses in 955.602 s of aggregate process time, compared with 40 in 1091.565 s for frozen v1. | One matched corpus and profile; UNSAT statuses are solver-only. The adjacent run records retain all treatments and negative ablations. |
| [Signed reconvergence ablation](results/synsat/NOTES_SIGNED_RECONVERGENCE_20261201.md) | The opt-in rule passed its focused correctness checks. | Its final measured treatment solved 35/72 versus 40/72 for frozen v1 and used about 17% more aggregate process time. It remains disabled by default. |
| [Essential-support component bound](../research/theorems/synsat/NOTES_ESSENTIAL_COMPONENT_BOUND.md) | On 30 paired six-input regression instances, the opt-in bound reduced SAT calls from 42 to 6 and conflicts from 8,574 to 4,221. | Three repetitions over small synthetic families; timing is exploratory and not a held-out performance claim. The initial lower-bound rule remains opt-in. |
| [C++ Percy development screen manifest](results/synsat/synsat_cpp_percy_screen_20261128/manifest.json) | Preserved implementation/profile comparison. | Development screen; see the manifest for its exact inputs and run scope. |
| [Full NPN4 Percy comparison](results/synsat/synsat_percy_npn4_full_20261201/README.md) | Full 220-class screen: 192/220 with cubes off and 216/220 with the then-default six-worker depth-2 auto split. | One seed, 60 s, high aggregate concurrency; witnesses were checked, UNSAT/minimum claims are not certificate-verified. |
| [Hard NPN4 worker/depth screens](results/synsat/synsat_cube_workers_hard_npn4_20261202/README.md) | Sixteen workers solved 5/8 selected hard targets; requested depth 3 fell back to depth 2 at budgets 5–9. | One seed on eight selected targets; UNKNOWN cases remain open; no SAT proof logs. |
| [Adaptive worker-policy screen](results/synsat/synsat_hard_auto_cube_policy_npn4_20261202/README.md) | Six workers below budget 8 and 16 from budget 8 solved 5/8, matching fixed 16 on the same screen. | Exploratory single-seed screen; three UNKNOWN; full 220 not rerun under this schedule. |
| [True-depth-3 cap probe](results/synsat/synsat_cube_cap_probe_npn4_20261202/README.md) | True depth 3 at budgets 8–9 solved 4/8 versus depth 2's 5/8. | Temporary proof-free 200,000-cube cap; negative one-seed result, not a maintained cap change. |
| [Restart-diversification screen](results/synsat/synsat_painless_restart_screen_20261202/README.md) | Three-worker restart rotation was faster on four SAT cases and slower on three UNSAT cases. | One paired trial; no independent SAT decode or retained proof files; option stays off by default. |

## Reproduction and storage

The main reproducible runner families are:

| Purpose | Runner | Output / profile |
| --- | --- | --- |
| Matched end-to-end Percy and SynSat synthesis | [`percy_like_benchmark.py`](../sat-search/experiments/percy_like_benchmark.py), with [`summarize_percy_like_benchmark.py`](../sat-search/experiments/summarize_percy_like_benchmark.py) | [`synsat_percy_frontend_parity_20261201/`](results/synsat/synsat_percy_frontend_parity_20261201/); manifests identify cap policy, seed, target set, and selected options. |
| Full NPN4 comparison and profile replay | [`percy_like_benchmark.py`](../sat-search/experiments/percy_like_benchmark.py) with `--kind npn4-full` | [`synsat_percy_npn4_full_20261201/`](results/synsat/synsat_percy_npn4_full_20261201/); stored-data verifiers and comparison script are beside the records. |
| Hard NPN4 cube-worker/depth analysis | [`cube_worker_sweep.py`](../sat-search/experiments/cube_worker_sweep.py), [`cube_depth_sweep.py`](../sat-search/experiments/cube_depth_sweep.py) | [`synsat_cube_workers_hard_npn4_20261202/`](results/synsat/synsat_cube_workers_hard_npn4_20261202/) and [`synsat_cube_depth_hard_npn4_20261202/`](results/synsat/synsat_cube_depth_hard_npn4_20261202/); recorded run logs are retained locally. |
| SynSat free-NOT AIG development screen | [`bench_aig_npn4.py`](../synsat/experiments/bench_aig_npn4.py) and [`summarize_aig_npn4.py`](../synsat/experiments/summarize_aig_npn4.py) | [`synsat_aig_dev_20261128/`](results/synsat/synsat_aig_dev_20261128/); use `--output-dir` to keep smoke runs separate from the preserved corpus. |
| Multi-output essential-support bound | [`multi_component_bound_bench.py`](../sat-search/experiments/multi_component_bound_bench.py) | [`multi_component_bound_bench.json`](results/synsat/multi_component_bound_bench.json) and its adjacent manifest. |
| Recursive constructive and solver-option ablation | [`recursive_constructive_solver_ablation.py`](../sat-search/experiments/recursive_constructive_solver_ablation.py) | [`recursive_constructive_solver_ablation_20261201/`](results/synsat/recursive_constructive_solver_ablation_20261201/). |
| Frozen legacy circuit baselines | [`run_baselines.py`](../sat-search/baselines/run_baselines.py) | The preserved baseline corpus remains under [`sat-search/results/baselines/`](../sat-search/results/baselines/); per-run labels keep their original circuit basis and verification status. |

## Historical source reports with unavailable raw runs

The reports [SynSat C++ timing](results/synsat/SYNSAT_CPP_TIMING_REPORT_20261129.md),
[SynSat optimization](results/synsat/SYNSAT_OPTIMIZATION_20261129.md), and
[SynSat mathematical pruning](../research/theorems/synsat/SYNSAT_MATHEMATICAL_PRUNING_20261129.md)
preserve measurements and negative/UNKNOWN outcomes from 2026-11-29. Their original raw run
directories and cited DRUP/CNF pairs are absent from this checkout. The report values remain part
of the research history, but these specific runs and certificate checks cannot be replayed here.

The run directories above retain the exact inputs and per-run manifests where those artifacts were
produced. Benchmark runners remain beside their implementations in `synsat/experiments/` and
`sat-search/experiments/`; benchmark outputs are grouped under `benchmarks/results/`. The migrated
source paths and the historical paths embedded in run manifests are documented in
[`LEGACY_MIGRATIONS.md`](results/synsat/LEGACY_MIGRATIONS.md). Embedded command lines and hashes
are intentionally preserved as captured, so reproducing an older run may require its original
source revision.

General SynSat results live under `benchmarks/results/synsat/`. The active lease-bound PEqualNP
target remains under `sat-search/results/pequalnp/` until its separate step is complete; do not
move its active record or artifacts as part of benchmark organization.
