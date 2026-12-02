# Rejected SynSat benchmark pilot

This pilot is preserved as a failed approach and is **not valid solver-comparison evidence**.
It used the free-NOT minimum labels in `sat-search/results/baselines/hard_npn4.jsonl` as expected answers for
`sat-search/verify/reference.py:sat_exists(..., basis="general")`. In that reference model, every NOT is a
counted gate, while the baseline corpus measures AIG size with free complemented edges. The
models therefore differ. The pilot's MapleChrono result for `npn4-016a` at G=8 disagreed with the
corpus minimum; this was a model mismatch, not evidence of a solver defect.

The partial JSONL and log are retained to document the failed comparison. Do not use their
timings or verdicts. The corrected matched free-NOT experiment is in
[`../synsat_aig_dev_20261128/README.md`](../synsat_aig_dev_20261128/README.md).
