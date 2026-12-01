# L-meta-1343 case-B alternate solver screen

## Question and scope

This run tests whether CaDiCaL 1.9.5 or Glucose 4.2 settles the exact,
previously untried size-19 case-B cube `b:1-1-4`. The task is the 11-input
crossing graph, an exact 18-gate monotone fan-in-two AND/OR budget, and pinned
prefix `OR(x6,x9)`, `OR(x7,x10)`, `OR(x1,x4)`. It uses the canonical fast
pruning flags and one solver job at a time.

## Prior records

Luna's repository scan found CaDiCaL 1.9.5 measurements on related size-19
case-A branches, but not this case-B cube:

- At a 20,000-conflict cap, five case-A split/control calls were all unknown.
  SAT calls took 2.1–2.5 s each after 0.92–1.00 s of setup.
- At a 500,000-conflict cap, the same calls were all unknown. Split calls
  took 39.8–45.4 s, and the unsplit control took 48.2 s, after roughly
  0.73–0.77 s of setup.
- No Glucose run record was found for a size-19 survivor.

Evidence: `NOTES_L1343.md` lines 638–650 and
`results/l1343_deeper_prefix_sat.jsonl`,
`results/l1343_deeper_prefix_sat_500k.jsonl`.

## Current run

Both backends used a 100,000-conflict per-call limit and a 15-second wall
cap. They reached the conflict limit first. The worker process was isolated
with a parent-side hard timeout as protection if an interrupt were ignored.

| Solver | SAT call | Whole `run_cube` | Worker wall | Conflicts | Decisions | Propagations | Result |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| CaDiCaL 1.9.5 (`cadical195`) | 13.762 s | 14.960 s | 14.975 s | 100,001 | 457,513 | 57,971,710 | conflict-limited; unknown |
| Glucose 4.2 (`glucose42`) | 9.299 s | 10.356 s | 10.373 s | 100,000 | 223,822 | 51,580,281 | conflict-limited; unknown |

Each call began with the same 20,999 variables, 144,522 clauses, and 53
truth-table rows. Both returned unknown; neither supplied a witness or an
UNSAT verdict. On this one cube, Glucose reached the configured conflict cap
faster than CaDiCaL. This is a useful candidate for repeated screening, not a
general solver ranking. The prior MapleChrono matched-wall run reached 65,461
conflicts in a 15-second SAT call and also returned unknown; it did not reach
the same 100,000-conflict endpoint in that run.

## Files and reproduction

- `run.json`: complete settings, source hashes, and solver results.
- `run_cadical195_telemetry.jsonl`, `run_glucose42_telemetry.jsonl`: per-call
  counters before and after solving.
- `../../experiments/l1343_case_b_other_solvers.py`: process-isolated runner.
- `../../experiments/l1343_case_b_solver_probe.py`: shared exact task and
  base instrumentation.

From the repository root:

```powershell
python -B sat-search/experiments/l1343_case_b_other_solvers.py --output sat-search/results/l1343_case_b_other_solvers/new_run.json --conflicts 100000 --wall-cap 15 --external-grace 0.5
```

The parent runs each solver serially, records the actual time, and kills a
worker that does not return by the wall cap plus grace. A kill is recorded as
unknown, never as UNSAT.
