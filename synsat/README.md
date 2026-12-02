# SynSat reference

This is the single normative reference for SynSat's supported code layout, interfaces, defaults,
build, and verification boundaries. Historical implementation reports are preserved under
[`archive/synsat/`](../archive/synsat/); measured runs and negative results are under
[`benchmarks/results/synsat/`](../benchmarks/results/synsat/). Changes to the circuit model or a
SynSat-internal heuristic default must also follow the authority and evidence rules in
[`AGENTS.md`](../AGENTS.md) and the measured promotion policy in
[`sat-search/workflow/SOLVER_OPTIMIZATION_POLICY.md`](../sat-search/workflow/SOLVER_OPTIMIZATION_POLICY.md).

## Components and scope

| Path | Responsibility |
|---|---|
| [`cdcl/`](cdcl/) | C++17 incremental CDCL solver over DIMACS CNF, with assumptions, model extraction, interrupt support, and optional DRUP/LRUP logging. |
| [`synthesis/`](synthesis/) | Exact-synthesis frontends, constructive witness search, multi-output synthesis, and opt-in mathematical bounds. |
| [`certificates/`](certificates/) | Standalone DRUP, LRUP, cube-certificate, and mathematical-certificate checkers. The DRUP checker is built from its own sources and does not link the solver core. |
| [`bindings/`](bindings/) | C API and Python adapter used by `cube_search.py` and synthesis jobs. |
| [`tests/`](tests/) | C++ unit tests, finite differential checks, frontend checks, and recorded validation inputs. |
| [`experiments/`](experiments/) | Benchmark drivers and prototype analyses. Their outcomes do not set defaults or upgrade evidence grades by themselves. |
| [`tools/`](tools/) | Reproducible generators and importers for checked small-function data. |

The CDCL solver accepts CNF; it has no built-in circuit semantics. The synthesis frontend supplies a
separate exact model. Its main single-output path is minimum-size synthesis in a free-NOT,
two-input AND-type AIG basis with a free output phase. It supports complete truth tables and partial
care sets, adds counterexample rows through CEGAR, and checks a candidate on every cared row before
returning it. The `--monotone` mode uses AND/OR only, with no input or output negation, and requires
the cared function to have a monotone extension. Multi-output synthesis and counted-NOT searches
are separate models; consult the exact options, source, and run manifest before transferring any
result between them.

The general-CNF research driver [`cube_search.py`](../sat-search/cube_search.py) uses this CDCL
solver through the Python binding and defaults to `--solver synsat`. This is the repository's
primary research-backend strategy where SynSat supports the required interface; explicit PySAT
backends remain available for comparison, independent checks, and justified fallbacks. It is not a
claim that SynSat is faster on every workload.

The public minimum-search API searches upward from a caller-supplied proved lower bound. That bound
must be sound for every target in the run. It is not a general exact-size or arbitrary-prefix API.
The optional full no-reapplication rule is restricted to increasing minimum search; it must not be
used to exclude circuits in arbitrary exact-size or pinned-prefix questions. The CLI encodes truth
tables in 64-bit hexadecimal values and therefore accepts at most six inputs. The row-vector C++ API
supports up to sixteen inputs.

## Defaults and solver selection

The CDCL reduction default is LBD, the restart default is geometric, and watched-literal blocking
is off. `size`, `scope`, and `tiered-lbd` reduction modes, other restart policies, branching and
clause simplifications remain options. In particular, `scope` is a research policy based on
variable-role metadata; it is not a globally preferred solver setting. Synthesis features that
change the encoded circuit family or remove candidates must be checked under their exact model and
option combination.

In the standard CEGAR profile, automatic cube splitting uses six workers and depth 2 for ordinary
budgets, and 16 workers for four-input searches at budgets at least 8. This schedule applies when
topology fences, CEGAR tracing, LRUP mode, a multi-worker seed portfolio, or a non-standard search
profile does not disable automatic splitting. The 16-worker setting follows the one-seed hard-NPN4
screen; the all-220 comparison predates this schedule and is not evidence for its full-suite effect.
See the [adaptive worker screen](../benchmarks/results/synsat/synsat_hard_auto_cube_policy_npn4_20261202/README.md),
[worker sweep](../benchmarks/results/synsat/synsat_cube_workers_hard_npn4_20261202/README.md),
[depth and cap results](../benchmarks/results/synsat/synsat_cube_depth_hard_npn4_20261202/README.md),
and [all-220 comparison](../benchmarks/results/synsat/synsat_percy_npn4_full_20261201/README.md).

`--portfolio-diversify-restarts` is opt-in. It requires `--portfolio N` with `N >= 2` and does
not combine with topology-fence search. Workers rotate among the built-in restart policies. The
one-trial seven-target screen was mixed: four SAT cases improved in wall time and three UNSAT
cases slowed down. It remains disabled by default; see the [restart-diversification
screen](../benchmarks/results/synsat/synsat_painless_restart_screen_20261202/README.md).

There is no repository-wide solver winner. Pick the synthesis engine and CDCL backend for the
instance family and encoding using the scope-matched process in
[`SEARCH_WORKFLOW.md`](../sat-search/workflow/SEARCH_WORKFLOW.md#choose-the-solver-and-settings-for-the-instance).
The frozen SynSat/Percy comparisons, full NPN4 profile pair, one-target formula controls, timeouts,
and negative results are kept with their manifests in
[`benchmarks/results/synsat/`](../benchmarks/results/synsat/).

## PEqualNP integration

The DIMACS CDCL interface can solve exact CNFs generated by PEqualNP-specific encodings. A
target-specific runner must still pin its circuit model, preserve assumptions in any checked
formula, independently validate decoded circuits, and check the exact proof/CNF pair before
assigning certificate evidence. Backend selection and target state remain per-step decisions in
the [PEqualNP entry point](../pequalnp/README.md); a solver verdict does not close a leased target
by itself.

## Build

Use CMake 3.16 or later and a C++17 compiler. From the repository root:

```powershell
cmake -S synsat -B synsat/build -DCMAKE_BUILD_TYPE=Release
cmake --build synsat/build --config Release --parallel 8
```

For a Visual Studio generator, configure with the installed generator and architecture, for example:

```powershell
cmake -S synsat -B synsat/build -G 'Visual Studio 18 2026' -A x64
cmake --build synsat/build --config Release --parallel 8
```

The retired `sat-search/native/experimental_cdcl/` path has a compatibility CMake entry for
lease-bound result runners that still resolve the historical executable location. It delegates to
this project and contains no solver code or separate options. To build the compatibility output at
`sat-search/native/experimental_cdcl/build/Release/`, use:

```powershell
cmake -S sat-search/native/experimental_cdcl -B sat-search/native/experimental_cdcl/build
cmake --build sat-search/native/experimental_cdcl/build --config Release --target synsat_synth_cli --parallel 8
```

New integrations should use the canonical `synsat/build` path.

The build produces `synsat_cli`, `synsat_synth_cli`, a shared library (`synsat.dll` on Windows),
and standalone checkers. Set `SYNSAT_LIBRARY` when the shared library is outside the default build
directory. The Python binding locates the standard `synsat/build` output automatically.

The DIMACS solver reads a file or standard input:

```powershell
synsat/build/Release/synsat_cli.exe --reduce lbd --stats input.cnf
```

The synthesis CLI accepts truth and care tables, budget bounds, and opt-in encoding/search options.
For example, a two-input XOR minimum query is:

```powershell
synsat/build/Release/synsat_synth_cli.exe --n 2 --tt 0x6 --start 1 --max 3
```

## Verification boundaries

- A returned SAT model is a solver witness. Check a synthesis witness independently with the
  original truth table or care set and the named circuit model.
- A DRUP/LRUP proof certifies an exact CNF. For synthesis, use the final CEGAR-expanded CNF and
  record the proof/CNF pair. This alone does not prove that the CNF represents every circuit in a
  separately stated target model; that transfer obligation must also be supported.
- Proof logging must be enabled before the first solve. When assumptions were used, the checked
  formula must include those assumptions as unit clauses.
- The general C++ synthesis encoder has finite computational checks and local audits; do not label
  the encoder's full circuit-to-CNF correspondence formally verified unless a matching proof is
  recorded. See the model-transfer boundary in
  [`exact-synthesis-reference-encodings.md`](../knowledge/papers/exact-synthesis-reference-encodings.md).
- Keep solver verdicts, independently checked witnesses, checked certificates, and formal theorems
  as separate evidence types, as required by [`AGENTS.md`](../AGENTS.md).

## Checks

After building from the repository root:

```powershell
ctest --test-dir synsat/build -C Release --output-on-failure
python -B synsat/tests/test_synsat.py
python -B synsat/tests/test_synthesis_frontend.py
```

The Python checks use the repository's configured `python-sat` environment and independent
reference/certificate utilities. They cover finite CNF families and selected exact-synthesis
targets; they do not prove correctness for every possible input.

## Historical evidence

The original implementation and optimization reports remain in [`archive/synsat/`](../archive/synsat/).
Each report keeps its original target scope, caps, timeouts, and status. The canonical benchmark
records are linked from [`benchmarks/results/synsat/`](../benchmarks/results/synsat/). Artifact
coverage varies by experiment; each directory's README and manifest state whether it contains
inputs, witnesses, certificates, and other files needed for reproduction.
