# Full NPN4 comparison: SynSat and Percy

## Question and scope

This run extends the paired SynSat/Percy comparison to all 220 nontrivial four-input NPN classes. The exhaustive orbit generator found 222 NPN classes total; the constant and single-literal classes (support 0 or 1) were excluded. The tested support distribution is 2 classes with support 2, 10 with support 3, and 208 with support 4. ABC and Cirbo were omitted as requested.

The objective is minimum circuit size for complete truth tables in the free-NOT, two-input AND/OR AIG basis. Each solver searches budgets 1 through 12. Every target pair runs Percy first and SynSat second in the same worker; eight target pairs run concurrently.

## Solver builds and settings

- **SynSat:** pre-adaptive `experimental_cdcl` C++20 CLI, source commit `31548aff3710311601a8f2d1b7e108caa037ca4d`, binary SHA-256 `398d492f9bc6f3079448a109b0f8b0485a59b09c9e1bb9cd7d1f76896e8c7437`; MSVC 19.51.36263.0. The frozen Percy-like baseline profile uses seed 1, one worker, first-counterexample CEGAR rows, sequential cardinality, Percy operator ordering, truth-table operators, colex fanins, no basic no-reapplication, symmetry variables, dynamic simulation variables, and explicitly disables cubes with `--cubes 0`. This is an uncubed baseline ablation: at this source commit, the CLI default auto-enabled six depth-2 cube workers with reuse under this CEGAR setup. The then-default results are recorded separately below. No solver-side time limit is passed; the harness enforces a strict 60-second outer cap. Portfolio and restart-diversification options are not enabled.
- **Percy:** CEGAR + Satoko, pinned source commit `3931696479a01d0065c84b3089b4fce52b7731fc`, binary SHA-256 `2a6f204071eb24bff4e2ae4433a50e95f3be690600a7b39d4bba2011c8622504`. It starts at budget 1, stops at 12, and receives a 60-second internal wall limit with a 5-second cleanup grace.

The earlier 165-class comparison used a different SynSat binary hash. Because that build did not match the requested C++20 executable, this report reruns all 220 classes under one consistent protocol rather than appending 55 results to the older run.

## Results

| Solver | Solved with a returned circuit | Unresolved at cap | Aggregate process time* |
| --- | ---: | ---: | ---: |
| Recorded pre-adaptive SynSat, `--cubes 0` | **192 / 220** | 28 | 2,596.44 s |
| Percy CEGAR + Satoko | 177 / 220 | 43 | 3,360.52 s |

Both solvers solved 177 classes. SynSat alone solved 15; Percy alone solved none; both remained unresolved on 28. Their reported minimum sizes agreed on all 177 jointly solved classes.

On the 177 jointly solved targets, median per-process time was 0.342519 seconds for SynSat and 0.675768 seconds for Percy. The median paired SynSat/Percy time ratio was 0.705228; SynSat was faster on 124 of those 177 targets. This is a single-seed result, not a repeated-seed estimate.

\*Aggregate process time sums individual solver process times across all targets; it is not wall-clock time for the parallel batch.

## Verification and limits

The result file contains 220 unique targets and no runner errors. The harness independently re-simulated every returned circuit. A second check using the project’s `sat-search/baselines/run_baselines.py` verifier rechecked all 369 returned circuits, including the AIG gate basis and complete four-input truth table: zero failures and zero size disagreements. Full stdout and stderr are retained in the logs directory.

The solvers’ increasing-budget UNSAT/SAT outcomes support computational minimum claims; no DRUP/LRAT proof artifacts were retained, so these are not certificate-verified proofs. The result is an end-to-end synthesis comparison and does not isolate CDCL speed from encoding, CEGAR policy, or preprocessing. One seed and a 60-second cap leave all timeout/UNKNOWN cases open.

This run measures SynSat’s single-thread profile per target. It does not measure restart diversification or clause
sharing.

## Pre-adaptive auto-cube comparison on all 220 classes

The uncubed run above preserves the earlier frozen profile. At the recorded source commit, the default used six depth-2 cube workers with encoding reuse when CEGAR was on and neither proof logging, portfolio mode, nor topology fences were requested. A second paired run used the same 220 targets, seed, solver builds, 60-second cap, Percy process, and remaining SynSat flags, omitting `--cubes 0` so that then-default applied. The adaptive policy added later is measured only on the [eight hard targets](../synsat_hard_auto_cube_policy_npn4_20261202/README.md) so far; this 220-class run must not be attributed to that policy.

| Solver/profile | Solved with returned circuit | Unresolved at cap | Aggregate process time* |
| --- | ---: | ---: | ---: |
| Then-default SynSat C++20, auto cubes | **216 / 220** | 4 UNKNOWN | 886.36 s |
| Percy CEGAR + Satoko, paired run | 176 / 220 | 44 TIMEOUT | 3,403.61 s |

Both solved 176 classes, SynSat alone solved 40, Percy alone solved none, and both remained unresolved on four. Gate
counts matched on every jointly solved class. On the 176 jointly solved classes, the median per-process time was
0.134347 seconds for SynSat and 0.598990 seconds for Percy; median paired SynSat/Percy time ratio was 0.258904.
SynSat was faster on 139 of those 176 targets.

The matched SynSat cube-on/cube-off comparison found 24 `UNKNOWN -> SAT` transitions, 192 `SAT -> SAT`, and four
`UNKNOWN -> UNKNOWN`, with no `SAT -> UNKNOWN` regressions. Auto cubes used 34.1% of the uncubed aggregate SynSat
process time; its median per-target time ratio was 0.356882, and it was faster on 175 of 220 targets. Percy was run
again in this second batch and its solve count changed from 177 to 176, a one-target timeout variation. These timing
and status comparisons use one seed and separate batches, not repeated-seed estimates.

The then-default pass had eight target-pair workers and up to six cube threads per active SynSat
process, so it could expose 48 SynSat worker threads at once. Percy runs single-threaded. Treat these
timings and cap outcomes as a practical default-profile screen, not as a CPU-core-normalized solver
speed comparison.

Independent verification checked all 392 circuits in the auto-cube paired run (176 Percy, 216 SynSat) and found zero
failures. The uncubed paired run also passed all 369 returned circuits. Neither run retained SAT proof logs, so
minimum claims are computationally tested with independently checked witnesses, not certificate-verified.

## Artifacts and reproduction

- [Run manifest](all220.manifest.json)
- [Raw paired records](all220.jsonl)
- [Summary](all220-summary.json)
- [Independent verification summary](independent-verification.json)
- [Auto-cube run manifest](all220-auto-cubes.manifest.json)
- [Auto-cube paired records](all220-auto-cubes.jsonl)
- [Auto-cube paired summary](all220-auto-cubes-summary.json)
- [Auto-cube independent verification](all220-auto-cubes-independent-verification.json)
- [Per-target cube-on/cube-off comparison](cube-profile-comparison.json)
- [Cube profile comparison script](compare_cube_profiles.py)
- [Independent verifier](verify_all220.py)
- [Pilot records](pilot.jsonl) and [pilot summary](pilot-summary.json)
- [Benchmark runner](../../../../sat-search/experiments/percy_like_benchmark.py)
- Full per-run output logs: [`logs/all220/`](logs/all220/) and
  [`logs/all220-auto-cubes/`](logs/all220-auto-cubes/) (440 solver logs per run)

The commands below reproduce the recorded runs only with the corresponding recorded binaries. The relative SynSat
path points to the adaptive binary after the December 2 default change; to reproduce the 216/220 result, rebuild
the pre-adaptive SynSat source commit and confirm binary hash `398d492f9bc6f3079448a109b0f8b0485a59b09c9e1bb9cd7d1f76896e8c7437`.
From the repository root, the recorded Percy binary was at
`C:\Users\Carson\Documents\PNP\circuit-synthesis-research\external\percy-build\percy_run.exe`; replace that
path if reproducing elsewhere. The C++20 SynSat binary was built at the relative path below.

```powershell
python -B sat-search/experiments/percy_like_benchmark.py `
  --kind npn4-full `
  --percy C:\Users\Carson\Documents\PNP\circuit-synthesis-research\external\percy-build\percy_run.exe `
  --synsat sat-search/native/experimental_cdcl/build/Release/synsat_synth_cli.exe `
  --cap 60 --workers 8 --seeds 1 --variant baseline `
  --output benchmarks/results/synsat/synsat_percy_npn4_full_20261201/replays/all220.jsonl `
  --summary benchmarks/results/synsat/synsat_percy_npn4_full_20261201/replays/all220-summary.json `
  --log-dir benchmarks/results/synsat/synsat_percy_npn4_full_20261201/replays/all220-logs `
  --baseline-label 'Recorded pre-adaptive SynSat experimental_cdcl C++20 build using the Percy-like baseline profile' `
  --synsat-source-commit 31548aff3710311601a8f2d1b7e108caa037ca4d `
  --percy-source-commit 3931696479a01d0065c84b3089b4fce52b7731fc `
  --synsat-build-note 'MSVC 19.51.36263.0, C++20; one worker; restart diversification disabled'
python -B benchmarks/results/synsat/synsat_percy_npn4_full_20261201/verify_all220.py `
  --prefix replays/all220 `
  --log-dir benchmarks/results/synsat/synsat_percy_npn4_full_20261201/replays/all220-logs
python -B sat-search/experiments/percy_like_benchmark.py `
  --kind npn4-full `
  --percy C:\Users\Carson\Documents\PNP\circuit-synthesis-research\external\percy-build\percy_run.exe `
  --synsat sat-search/native/experimental_cdcl/build/Release/synsat_synth_cli.exe `
  --cap 60 --workers 8 --seeds 1 --variant current-default-auto-cubes `
  --output benchmarks/results/synsat/synsat_percy_npn4_full_20261201/replays/all220-auto-cubes.jsonl `
  --summary benchmarks/results/synsat/synsat_percy_npn4_full_20261201/replays/all220-auto-cubes-summary.json `
  --log-dir benchmarks/results/synsat/synsat_percy_npn4_full_20261201/replays/all220-auto-cubes-logs
python -B benchmarks/results/synsat/synsat_percy_npn4_full_20261201/verify_all220.py `
  --prefix replays/all220-auto-cubes `
  --log-dir benchmarks/results/synsat/synsat_percy_npn4_full_20261201/replays/all220-auto-cubes-logs
python -B benchmarks/results/synsat/synsat_percy_npn4_full_20261201/compare_cube_profiles.py
```
