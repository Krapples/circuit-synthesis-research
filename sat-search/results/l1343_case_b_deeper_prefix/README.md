# L-meta-1343 case-B deeper-prefix screen

## Question and scope

For the size-19 case-B survivor `b:1-1-4`, which next gate can still fit in
the exact 18-gate monotone AND/OR budget? The prefix before this screen is
`OR(x6,x9)`, `OR(x7,x10)`, `OR(x1,x4)`. The next gate must follow the
repository's colex order, giving 168 typed AND/OR candidates over 14 wires.

## Ordered-budget result

The optimized threshold screen finished all 168 candidates in **1.7945 s**:
167 were excluded and one remained open, `OR(x6,x7)`.

I then compared every optimized decision with the full
`cube_search.ordered_prefix_bound`. The check finished in **70.9199 s**:
168/168 decisions agreed, with zero mismatches. The full bound for the sole
survivor `OR(x6,x7)` is exactly 18, equal to the gate budget. Thus, under this
ordered-bound screen, every continuation except this one is ruled out for
the fixed prefix. This is computationally validated against the full bound;
it is not a Lean theorem or a full circuit exclusion for the remaining branch.

## SAT probes on the sole remaining continuation

The tested prefix is now
`OR(x6,x9)`, `OR(x7,x10)`, `OR(x1,x4)`, `OR(x6,x7)`, with 14 gates left.
Both solvers use the canonical fast monotone flags. The initial SAT model had
20,999 variables, 136,938 clauses, and 53 truth-table rows.

| Solver and cap | SAT-call time | Whole `run_cube` | Worker wall | Conflicts | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| MapleChrono, 100k / 15 s | 14.15 s | 15.006 s | 15.021 s | 89,143 | wall-interrupted; unknown |
| Glucose 4.2, 100k / 15 s | 8.195 s | 9.059 s | 9.075 s | 100,000 | conflict-limited; unknown |
| Glucose 4.2, 500k / 60 s | 58.074 s | 59.021 s | 59.035 s | 508,100 | conflict-limited; unknown |

No SAT call returned a circuit or an UNSAT result. No full-function witness
check ran. The 500k-conflict Glucose call reported 508,100 conflicts, so its
conflict cap is approximate at this scale; the 60-second process wall guard
remained available and was not needed.

## Artifacts

- `manifest.json`: the 168-candidate threshold screen plan.
- `threshold.jsonl`: all 168 optimized decisions.
- `verify_manifest.json`: the full-bound cross-check plan.
- `verify.jsonl`: all 168 full-bound comparisons and timings.
- `sat_manifest.json`: the 100k MapleChrono/Glucose probe plan.
- `sat.json` and `sat_*_telemetry.jsonl`: 100k solver results and counters.
- `longer_sat_manifest.json`: the justified 500k Glucose run plan.
- `glucose_500k.json` and `glucose_500k_glucose42_telemetry.jsonl`: longer-run result and counters.
- `../../experiments/l1343_case_b_deeper_prefix.py`: reusable screen and verification driver.
- `../../experiments/l1343_case_b_other_solvers.py`: process-isolated SAT driver with extra pinned gates.

Reproduction commands are recorded verbatim in the manifests. All SAT runs
were serial. The ordered-bound batches used eight workers; no SAT was run in
parallel with them.

## Current obligation

The fixed branch with `OR(x6,x7)` remains open after a 500k-conflict Glucose
search. The remaining work is to find a stronger sound structural bound for
that one prefix or obtain a full witness/UNSAT result with additional search.
