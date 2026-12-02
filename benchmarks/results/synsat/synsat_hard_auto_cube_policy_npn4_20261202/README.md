# Adaptive auto-cube policy on hard NPN4 targets

## Question and policy

Does selecting the cube-worker count by input size and budget retain the fixed-16-worker solve count on the
selected hard NPN4 set while avoiding 16 workers on the earlier budgets?

The automatic policy now uses six cube workers generally and 16 workers when `n == 4` and the current gate budget
is at least 8. The existing default cube depth remains 2. This is used by the standard automatic CEGAR path when
the topology fence, CEGAR trace, LRUP proof mode, and multi-worker seed portfolio do not disable automatic
splitting. An explicit `--cubes N` setting still takes precedence. The threshold at budget 8 starts the later
portion of these searches; the selected solved targets return candidates at budgets 9 or 10, so the 16-worker
split covers their late exclusions and candidate checks.

## Validation setup

The Release x64 C++20 binary was rebuilt from the adaptive source. The benchmark harness ran one target at a time,
with seed 1, a strict 60-second outer cap, the current default CEGAR row and operator profile, and no explicit
`--cubes` or `--cube-depth` argument. Thus the run exercised the automatic policy and the default depth 2. Percy
was skipped. The exact eight targets are the four UNKNOWN classes plus the four slowest solved classes from the
previous hard-target screen: `npn4-1668`, `1669`, `166a`, `166b`, `166e`, `1681`, `1683`, and `16ad`. Their set
digest is `7bd306508b16c9490c867b3187c973dba6264dc073e9053d78bcdbb2d3c15bc`.
The generic harness summary labels absent Percy arms as `PROCESS_ERROR`; these were intentional skips, as recorded
by `percy_rerun: false` in the manifest, and no Percy process was launched in this check.

## Results

| Target | Result | Process time | Witness checked |
| --- | --- | ---: | --- |
| `npn4-1668` | SAT, 9 gates | 13.33 s | yes |
| `npn4-1669` | SAT, 10 gates | 12.92 s | yes |
| `npn4-166a` | SAT, 9 gates | 6.72 s | yes |
| `npn4-166b` | UNKNOWN at cap | 60.03 s | — |
| `npn4-166e` | SAT, 9 gates | 6.16 s | yes |
| `npn4-1681` | UNKNOWN at cap | 60.01 s | — |
| `npn4-1683` | UNKNOWN at cap | 60.02 s | — |
| `npn4-16ad` | SAT, 9 gates | 7.69 s | yes |
| **Total / median** | **5/8 SAT** | **226.87 s / 13.12 s** | **5 passed, 0 failed** |

The adaptive policy solved the same five targets as fixed 16 workers. Against the earlier one-seed runs on the
same subset, fixed six workers solved 4/8 with 320.02 aggregate seconds and a 44.61-second median; fixed 16 solved
5/8 with 252.15 aggregate seconds and a 20.02-second median. The adaptive run's median and aggregate time were
lower than fixed 16. That comparison used one target at a time; the earlier worker sweep adjusted concurrent
target count to keep aggregate cube-worker pressure near 22 (three simultaneous jobs at six workers, one at 16).
The 60-second caps and target set match, but each setting was run only once, so timing differences remain exploratory.

## Scope and artifacts

This is computational evidence for a narrow hard-NPN4 default heuristic, not a verified runtime guarantee or a
global winner. Three targets remain UNKNOWN, and no SAT proof logs were retained. The previous full-220 screen
(216/220 for six workers) predates this adaptive policy; those solve counts and timings must not be attributed to
the updated default until all 220 are rerun.

- Run records and harness manifest: [`adaptive-hard-eight.jsonl`](adaptive-hard-eight.jsonl),
  [`adaptive-hard-eight.manifest.json`](adaptive-hard-eight.manifest.json)
- Summary: [`adaptive-hard-eight-summary.json`](adaptive-hard-eight-summary.json)
- Full solver logs: [`logs/`](logs/)
- Prior fixed-worker evidence: [`worker sweep`](../synsat_cube_workers_hard_npn4_20261202/README.md)
- Depth evidence supporting depth 2: [`depth sweep`](../synsat_cube_depth_hard_npn4_20261202/README.md)
