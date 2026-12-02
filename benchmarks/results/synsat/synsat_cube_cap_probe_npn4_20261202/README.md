# Bounded true-depth-3 cube-cap probe

## Question and setup

Does allowing the requested depth-3 split to run at budgets 8 and 9 help on the same eight hard NPN4 targets?

The probe temporarily raised the cube cap to 200,000 only when `n == 4`, the budget was 8 or 9, and proof output
and LRUP were disabled. All other budgets retained `kMaxCubes = 4,096`. It used 16 cube workers, requested depth 3,
seed 1, a 60-second strict outer cap, and one target process at a time. This makes the actual depth-3 partitions
active at k=8 (89,100 cubes) and k=9 (163,350 cubes); depth, worker count, and cap are recorded in the manifest.
The eight targets and their SHA-256 digest match the [earlier hard-target screen](../synsat_cube_workers_hard_npn4_20261202/README.md).

The change was temporary and proof-free. The probe source and executable hashes are in the manifest; after the run,
the source was restored to commit `ad113d3` and the normal Release C++20 CLI was rebuilt (SHA-256
`16fae0c520a89d251f7ece3cd43d9a6973de1883569b16887e9437a51cc690cb`). The existing certificate limit remains
4,096; this probe does not establish that larger splits work with proof generation or certificate checking.

The temporary rule was:

```cpp
const long long cube_limit =
    (n == 4 && budget >= 8 && budget <= 9 &&
     !options.produce_proof && !options.lrup_proof)
        ? 200000
        : kMaxCubes;
```

The loop used `cube_limit` in place of `kMaxCubes` for both `cube_count` saturation and the depth-fallback check.
The saved runner replays the eight targets serially against the probe binary. Replaying requires a separate
worktree at source commit `ad113d3`, reapplying the temporary patch, rebuilding the C++20 Release CLI, and placing
that build at the recorded probe-binary path. The runner checks both recorded hashes before it starts and refuses
to run against the restored source. It requires a new output directory so a replay cannot overwrite this packet.
From the repository root, create the historical worktree, apply the patch, build the binary, then run:

```powershell
python -B benchmarks/results/synsat/synsat_cube_cap_probe_npn4_20261202/run_probe.py `
  --historical-worktree C:\temp\synsat-cap-probe-ad113d3 `
  --output-dir benchmarks/results/synsat/synsat_cube_cap_probe_npn4_20261202/replays/depth3-cap-probe
```

## Results

| Target | Result | Process time | Witness independently checked |
| --- | --- | ---: | --- |
| `npn4-1668` | SAT, 9 gates | 12.81 s | yes |
| `npn4-1669` | SAT, 10 gates | 12.68 s | yes |
| `npn4-166a` | SAT, 9 gates | 6.55 s | yes |
| `npn4-166b` | UNKNOWN at cap | 60.03 s | — |
| `npn4-166e` | SAT, 9 gates | 4.71 s | yes |
| `npn4-1681` | UNKNOWN at cap | 60.02 s | — |
| `npn4-1683` | UNKNOWN at cap | 60.02 s | — |
| `npn4-16ad` | UNKNOWN at cap | 60.03 s | — |
| **Total / median** | **4/8 SAT** | **276.84 s / 36.41 s** | **4 passed, 0 failed** |

The matched fixed-16, depth-2 screen solved 5/8, with a 21.00-second median and 242.32 aggregate seconds. True depth 3
at k=8–9 therefore lost one solved target and increased both the median and aggregate time in this one-seed screen.
`npn4-16ad` is the changed outcome: depth 3 returned UNSAT at k=8 in 4.12 seconds, then did not finish its k=9 search
within the cap. Its k=9 partition contains 163,350 cubes. Depth 2 had returned a 9-gate witness for this target.

## Conclusion and limits

Keep the 4,096 cap and default requested depth 2. The earlier requested-depth-3 run looked similar to depth 2 because
the cap lowered it to depth 2 on the hard budgets; this probe tested true depth 3 there and did not improve the
solve count. Results are still one-seed computational evidence: four targets remain UNKNOWN, no proof logs were
generated, and the result does not rule out a different outcome under another seed or a larger time cap.

- Per-target records: [`cube-cap-probe.jsonl`](cube-cap-probe.jsonl)
- Summary: [`cube-cap-probe-summary.json`](cube-cap-probe-summary.json)
- Settings and source/binary hashes: [`cube-cap-probe.manifest.json`](cube-cap-probe.manifest.json)
- Serial probe runner: [`run_probe.py`](run_probe.py)
- Full logs: [`logs/`](logs/)
- Fixed-depth comparison: [`depth sweep`](../synsat_cube_depth_hard_npn4_20261202/README.md)
