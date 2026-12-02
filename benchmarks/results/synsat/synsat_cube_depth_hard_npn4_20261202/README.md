# SynSat cube-depth sweep with 16 workers

## Setup

This sweep keeps `--cubes 16` fixed and tests requested depths 1, 2, and 3 on the same eight hard NPN4 classes used
in the [worker-count sweep](../synsat_cube_workers_hard_npn4_20261202/README.md). It uses the current C++20 binary,
seed 1, the same CEGAR profile, one target process at a time, and a 60-second outer cap per run. Depth 2 is rerun
as a matched control.

Depth 4 was omitted. `solve_budget_cubes` reduces the requested depth whenever the cube product would exceed the
4,096-cube limit. At four inputs, the selector count per gate is `C(4 + gate, 2)`. Requested depth 3 is therefore
lowered to depth 2 for budgets 5–9: e.g. budget 5 has `15 * 21 * 28 = 8,820` depth-3 cubes, while depth 2 has
`21 * 28 = 588`; budget 9 has `45 * 55 * 66 = 163,350` at depth 3 and `55 * 66 = 3,630` at depth 2. Thus the
depth-3 request does not produce a finer split on the upper-budget work for these hard targets. See the independent
[effective-depth audit](hard-cube-depth-independent-audit.json).

## Results

| Requested `--cube-depth` | Solved | UNKNOWN | Median process time | Sum of process times |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 4/8 | 4 | 49.62 s | 360.36 s |
| 2 | **5/8** | **3** | 21.00 s | 242.32 s |
| 3 | **5/8** | **3** | **18.65 s** | **238.79 s** |

Depths 2 and 3 solved the same five targets: `npn4-1668`, `npn4-1669`, `npn4-166a`, `npn4-166e`, and `npn4-16ad`.
Depth 1 missed `npn4-1668` and solved four. All depths left `npn4-166b`, `npn4-1681`, and `npn4-1683` UNKNOWN.

Requested depth 3 was modestly faster in this one-seed screen, but it was effectively depth 2 on budgets 5–9. The
timing difference comes from the lower-budget part of the run and is too small, on one seed, to justify changing
the depth setting. A later bounded cap probe enabled true depth 3 at budgets 8–9 and solved 4/8, versus 5/8 for
the matched fixed-16 depth-2 run, with higher median and aggregate time. **Depth 2 remains the better-supported
choice for these hard targets.** See the [bounded cap probe](../synsat_cube_cap_probe_npn4_20261202/README.md).

All 14 returned circuits passed independent full-truth-table and AIG-basis verification. There were no gate-count
disagreements between depths. No SAT proof logs were retained; these remain computational results, and the three
UNKNOWN cases remain open.

## Artifacts

- [Independent verification and effective-depth audit](hard-cube-depth-independent-audit.json)
- [Sweep summary](hard-cube-depth-sweep-summary.json)
- [Run manifest](hard-cube-depth-sweep.manifest.json)
- [All per-target records](hard-cube-depth-sweep.jsonl)
- [Depth-sweep runner](../../../../sat-search/experiments/cube_depth_sweep.py)
- [Independent verifier](../../../../sat-search/experiments/verify_hard_cube_depth_sweep.py)
- Full per-run logs: [`logs/`](logs/) (24 solver logs)
