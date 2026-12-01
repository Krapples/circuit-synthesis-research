# L-meta-1343 case-B hard-cube probe

## Question and scope

Can either preferred `cube_search.py` backend settle an untouched hard cube
from the size-19 survivor set in a short, bounded run?

The probe selected `b:1-1-4` from `l1343_full.tasks_for(19)`: 11 inputs, the
16 graph edges listed in the run JSON, an exact 18-gate monotone fan-in-two
AND/OR budget, and prefix `OR(x6,x9)`, `OR(x7,x10)`, `OR(x1,x4)`. The last
gate is the pinned cube branch. The task is one cube only; solver `UNSAT`
would exclude only this cube, and an unknown result leaves it open.

The script uses the repository's canonical monotone `--fast` flags, disables
persistent-solver reuse, and runs only one solver job at a time. Each run has
a 15-second wall cap. Two attempts were made because the first exposed a
backend difference in the nominal conflict cap.

## Results

| Attempt | Solver | Configured conflicts per call | Wall seconds | Reported conflicts | Decisions | Propagations | Outcome |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| Initial | MapleChrono | 20,000 | 5.03 | 20,000 | 1,713,652 | 11,966,223 | stopped at conflict cap; unknown |
| Initial | MapleCM | 20,000 | 15.28 | 90,620 | 164,206 | 0 | wall interrupt; unknown |
| Matched wall | MapleChrono | 100,000 | 15.94 | 65,461 | 2,886,267 | 36,154,178 | wall interrupt; unknown |
| Matched wall | MapleCM | 100,000 | 15.50 | 82,182 | 152,088 | 0 | wall interrupt; unknown |

The matched-wall run did not find a witness or prove UNSAT. Both runs made one
SAT call over the same 20,999-variable model; solver-reported clause counts
were 109,005 for MapleChrono and 106,475 for MapleCM. The zero MapleCM
propagation count is treated as an unavailable statistic. Since the first
screen shows that the same PySAT conflict budget did not constrain MapleCM
in the same way, do not compare conflict counts as equal-work measurements.
The matched-wall pass compares only bounded elapsed-time progress, and the
search remains open.

## Files

- `run.json`: initial 20,000-conflict screen.
- `run_maplechrono_telemetry.jsonl`, `run_maplecm_telemetry.jsonl`: initial
  per-call counters.
- `matched_wall.json`: 100,000-conflict-ceiling, matched-wall screen.
- `matched_wall_maplechrono_telemetry.jsonl`,
  `matched_wall_maplecm_telemetry.jsonl`: matched-wall per-call counters.
- `../../experiments/l1343_case_b_solver_probe.py`: reproducible driver.

## Reproduction

From the repository root:

```powershell
python -B sat-search/experiments/l1343_case_b_solver_probe.py --output sat-search/results/l1343_case_b_solver_probe/new_run.json --conflicts 20000 --wall-cap 15
python -B sat-search/experiments/l1343_case_b_solver_probe.py --output sat-search/results/l1343_case_b_solver_probe/new_matched_wall.json --conflicts 100000 --wall-cap 15
```

Both commands refuse to overwrite existing output files. The wall interrupt
may exceed the nominal cap slightly while the solver returns and cleanup runs.
