# Legacy SynSat benchmark locations

These benchmark records were moved from the legacy research results folder into the benchmark
collection. Run outcomes, manifests, proof artifacts, and negative results remain represented in
the new locations. The table records the moved collections and standalone artifacts.

| Former location | Current location | Evidence class |
| --- | --- | --- |
| `sat-search/results/synsat_percy_frontend_parity_20261201/` | `benchmarks/results/synsat/synsat_percy_frontend_parity_20261201/` | Matched Percy/SynSat synthesis corpus, run manifests, proof material, and negative ablations |
| `sat-search/results/synsat_aig_dev_20261128/` | `benchmarks/results/synsat/synsat_aig_dev_20261128/` | AIG policy development screen; no SynSat M−1 query closed |
| `sat-search/results/synsat_cpp_percy_screen_20261128/` | `benchmarks/results/synsat/synsat_cpp_percy_screen_20261128/` | Non-held-out C++ Percy development screen |
| `sat-search/results/synsat_cpp_smoke_20261128/` | `benchmarks/results/synsat/synsat_cpp_smoke_20261128/` | Smoke run records |
| `sat-search/results/synsat_npn4_dev_20261128/` | `benchmarks/results/synsat/synsat_npn4_dev_20261128/` | Rejected model-mismatch pilot; retained as negative evidence |
| `sat-search/results/recursive_constructive_solver_ablation_20261201/` | `benchmarks/results/synsat/recursive_constructive_solver_ablation_20261201/` | Matched recursive-constructive solver-option ablation |
| `sat-search/results/multi_component_bound_bench.json` and `.manifest.json` | `benchmarks/results/synsat/multi_component_bound_bench.json` and `.manifest.json` | Thirty paired synthetic instances; exploratory component-bound ablation |
| Six newer SynSat packets under `sat-search/results/synsat_*_20261202/` and `synsat_percy_npn4_full_20261201/` | Matching directories under `benchmarks/results/synsat/` | Full NPN4 comparison, restart screen, worker/depth/adaptive/cap experiments; manifests, records, verifiers, and available raw logs retained |

## Historical source hashes and paths

The run manifests retain source hashes, commands, and execution paths captured by their original
runs. Those embedded paths intentionally keep the old locations; source hashes identify the bytes
used for each run, not necessarily the current contents at the moved source path. Reproducing an
old run requires recovering the matching source revision or source bytes, then using the current
benchmark output location. The recursive-constructive runner's current input and default output
paths point to the migrated benchmark files.

The four smaller collections listed above were checked against their tracked source files: 27
files remain byte-identical, while the NPN4 README and recursive ablation report received path and
provenance clarifications. The frontend parity corpus contains 93 DRUP proof files. Forty-seven
large proofs were gzip-compressed; all 93 current raw or decompressed proofs match their original
tracked contents after normalizing checkout CRLF line endings to LF. The compression manifest
records compressed and decompressed hashes and sizes, paired CNF hashes, checker results, and 43
historical hash discrepancies without altering the old run records. The retained certificate
bytes were independently checked against their exact CNFs; this verifies those CNFs as UNSAT and
does not prove completeness of the synthesis encoding.

The benchmark JSONL files were previously ignored by the global `*.jsonl` rule after relocation.
The repository ignore rules now explicitly retain JSONL files under `benchmarks/results/`, so the
moved runs will be included in clean clones.

The newer SynSat packets also had raw logs under the ignored `sat-search/logs/` tree. Their available
logs were copied into each benchmark packet's `logs/` directory; original log paths in run manifests
remain unchanged as provenance. Benchmark `.log` files under `benchmarks/results/` are explicitly
retained by the ignore rules.

The standalone `multi_component_bound_bench.manifest.json` retains the former build path in its
`binary` field, and the result JSON retains the former absolute build path. Those values are run
provenance. The manifest's result locator now names the result at its canonical location. The
current runner lives at `sat-search/experiments/multi_component_bound_bench.py`; its default binary
and output resolve to `synsat/build/Release/synsat_synth_cli.exe` and
`benchmarks/results/synsat/multi_component_bound_bench.json`.
