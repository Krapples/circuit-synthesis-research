# SynSat cube-worker sweep on hard NPN4 classes

## Question and selection

Which explicit `--cubes N` setting is most useful on hard four-input synthesis targets? In this CLI, `N` is the
number of cube-worker threads; `--cube-depth 2` controls the partition. The sweep fixes depth 2 and compares worker
counts 0, 1, 2, 4, 6, 8, 11, 16, and 22.

The eight targets are selected from the pre-adaptive full-220 run: the four that remained UNKNOWN at the
60-second cap (`npn4-1669`, `npn4-1681`, `npn4-1683`, `npn4-166b`) and the four slowest targets that did solve
(`npn4-1668`, `npn4-16ad`, `npn4-166a`, `npn4-166e`). One seed (1), the same C++20 binary and CEGAR profile, and a
strict 60-second per-run cap were used throughout. Target jobs were scheduled so the batch used at most about 22
cube-worker threads at once.

## Results

| `--cubes` workers | Solved | UNKNOWN | Median process time | Sum of process times | Concurrent target jobs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0/8 | 8 | 60.03 s | 480.23 s | 8 |
| 1 | 2/8 | 6 | 60.02 s | 427.88 s | 8 |
| 2 | 2/8 | 6 | 60.03 s | 415.86 s | 8 |
| 4 | 4/8 | 4 | 52.03 s | 344.54 s | 5 |
| 6 | 4/8 | 4 | 44.61 s | 320.02 s | 3 |
| 8 | 4/8 | 4 | 47.00 s | 298.46 s | 2 |
| 11 | **5/8** | **3** | 36.11 s | 290.58 s | 2 |
| **16** | **5/8** | **3** | **20.02 s** | 252.15 s | 1 |
| 22 | **5/8** | **3** | 20.14 s | **243.43 s** | 1 |

Counts 11, 16, and 22 solved the same five targets: `1668`, `1669`, `166a`, `166e`, and `16ad`. The remaining
`166b`, `1681`, and `1683` timed out at all tested counts. Sixteen workers is the balanced single-target setting
from this screen: it matched the best solve count, had the lowest median per-target time, and used six fewer
threads than 22. Twenty-two had 3.5% lower summed process time, while its median was 0.12 seconds slower. With one
seed, that small timing difference does not establish that 22 is faster in general.

## Limits

This is a computational screen on eight selected four-input functions. It does not establish that 16 workers is
best on other NPN4 targets, other input sizes, or other bases. The three UNKNOWN cases remain open at the tested
cap. Every returned circuit passed the independent truth-table/AIG verifier and no gate-count disagreements
occurred across worker settings; no SAT proof logs were retained. The screen motivated the automatic six/16-worker schedule
for the high-budget portion of four-input searches; the subsequent validation is recorded in
[`the adaptive-policy result`](../synsat_hard_auto_cube_policy_npn4_20261202/README.md).

The `--cubes 0` runs are single-solver controls, while positive values split work across cube threads. Concurrent
target-job limits differ by setting to keep total cube-worker pressure near 22, so the process-time medians compare
per-target wall latency under a controlled aggregate worker budget. The full row-by-row timings and launch policy
are in the manifests and audit JSON.

## Artifacts

- [Independent audit and all-setting comparison](hard-cube-worker-independent-audit.json)
- [Initial sweep summary](hard-cube-worker-sweep-summary.json)
- [Initial sweep manifest](hard-cube-worker-sweep.manifest.json)
- [Initial sweep records](hard-cube-worker-sweep.jsonl)
- [16/22 extension summary](hard-cube-worker-extension-summary.json)
- [16/22 extension manifest](hard-cube-worker-extension.manifest.json)
- [16/22 extension records](hard-cube-worker-extension.jsonl)
- [Sweep runner](../../../../sat-search/experiments/cube_worker_sweep.py)
- [Independent verifier](../../../../sat-search/experiments/verify_hard_cube_worker_sweep.py)
- Full per-run logs: [`logs/`](logs/) (72 solver logs)
