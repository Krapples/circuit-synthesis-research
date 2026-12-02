# SynSat free-NOT AIG development screen

## Question and scope

Does SynSat's LBD, clause-size, or circuit-scope learned-clause policy improve solve time on
the repository's exact free-NOT AIG CNFs relative to the established MapleChrono baseline?

This is a **development screen**, not a held-out benchmark. The three hard NPN4 targets have
prior measurements in the repository. Each solver received the same encoding and the same
deterministically shuffled clause order for each target, budget, and seed. MapleChrono had a
10-second interrupt cap. SynSat challengers used `max(10 s, 1.5 x the matched MapleChrono wall
time)`; the original fixed-10-second runs remain preserved, and `summary.json` selects the most
generous rerun for each query. The AIG minimum labels come from the verified records in
`sat-search/results/baselines/screen_npn4_clean.jsonl`.

The model is the one used by `sat-search/baselines/runners.py:free_not_sat`: exactly `b` two-input
AND/OR binary nodes, free NOT through complemented edges, and no XOR. SynSat was run directly on
the CNF produced by `sat-search/theory/phase_budget_cnf.py:encode`, with inverter-source budget
`n+b`. The
selected budgets are M−1 (expected UNSAT) and M (expected SAT), for M the recorded minimum.
MapleChrono is the PySAT baseline selected for PySAT drivers in
`sat-search/workflow/SEARCH_WORKFLOW.md`.

## Results

Each cell is completed answers / 9; `open` counts timeouts. All completed SAT results passed the
independent AIG simulator. SynSat did not finish any M−1 query within the cap, so no new UNSAT
exclusions or SynSat DRUP certificates were obtained on these hard targets.

| Solver | M−1 UNSAT | M SAT | Paired M SAT median wall-time ratio vs MapleChrono |
| --- | ---: | ---: | ---: |
| MapleChrono | 3/9 (6 open) | 6/9 (3 open) | 1.00 |
| SynSat LBD | 0/9 (9 open) | 6/9 (3 open) | 0.45 (5 pairs) |
| SynSat size | 0/9 (9 open) | 7/9 (2 open) | 0.16 (4 pairs) |
| SynSat scope | 0/9 (9 open) | 4/9 (5 open) | 0.31 (2 pairs) |

All 27 SynSat M−1 samples remained open at their matched caps (about 12.5–15.4 s), while
MapleChrono completed 3/9 UNSAT runs. The paired runtime ratios include only same-target,
same-seed cases where both solvers returned SAT; timeouts are censored rather than treated as
slow solved samples. Pair counts are small, and targets were selected from previously difficult
cases. These measurements do not justify switching the solver default or claiming a general
speedup. They suggest that SynSat can be a useful witness finder, especially with size-based
deletion, while proving the below-minimum UNSAT side remains the main weakness.

## Reproduction and artifacts

From the repository root, run the baseline stage first and then each SynSat stage. The script
rewrites the corresponding stage file and the manifest with source hashes.

```powershell
python -B synsat/experiments/bench_aig_npn4.py --stage baseline --target npn4-016a --timeout 10
python -B synsat/experiments/bench_aig_npn4.py --stage synsat --target npn4-016a --timeout 10 --auto-cap
python -B synsat/experiments/summarize_aig_npn4.py
```

Repeat the first two commands for `npn4-0116` and `npn4-0168`. The JSONL files preserve each
seed's verdict, wall and solve time, clause hash, counters, cap, and witness-check outcome;
`summary.json` contains aggregate and paired statistics. Full command output is under
`sat-search/logs/synsat_aig_bench_*.log` and `sat-search/logs/synsat_aig_autocap_*.log`.

An earlier pilot in `benchmarks/results/synsat/synsat_npn4_dev_20261128/` applied free-NOT AIG minima to
the different counted-NOT `reference.sat_exists` model. It was rejected after the G=8 mismatch
and is preserved only as a failed approach; its timing is not part of this screen.

## Next step

Keep LBD as the production default and keep the scope heuristic experimental. Improve hard UNSAT
performance first, then create an untouched target split and repeat the same budget/seed protocol
with memory measurements before considering any default change.
