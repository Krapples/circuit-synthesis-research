# SynSat: experimental in-house CDCL engine

SynSat is a small C++17 CDCL implementation for research and integration with the exact circuit
synthesis search. It provides LBD-primary and size-primary reduction baselines and an
experimental `scope` reduction policy that uses circuit variable roles, gate/row scope, and role
histogram features. The scope policy is a hypothesis-driven prototype; it has no performance claim
until it is evaluated on a frozen, held-out corpus.

The first matched free-NOT AIG development screen is documented in
[`results/synsat_aig_dev_20261128`](../../results/synsat_aig_dev_20261128/README.md). On three
previously measured hard NPN4 targets, LBD found 6/9 and size found 7/9 minimum-size witnesses
under caps matched to MapleChrono, but none of 27 below-minimum SynSat runs finished UNSAT. The
screen is small, censored, and not held out; it leaves LBD as the default and makes stronger
UNSAT performance the next engineering target.

## Build

From this directory, with CMake on `PATH`:

```powershell
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --config Release
```

On the current Windows workstation, use Visual Studio's bundled CMake and generator:

```powershell
$cmake = 'C:\Program Files\Microsoft Visual Studio\18\Community\Common7\IDE\CommonExtensions\Microsoft\CMake\CMake\bin\cmake.exe'
& $cmake -S . -B build -G 'Visual Studio 18 2026' -A x64
& $cmake --build build --config Release -- /verbosity:minimal
```

This produces `synsat_cli` and a shared library (`synsat.dll` on Windows). The Python integration
finds the library under `build`; set `SYNSAT_LIBRARY` to its full path if you build elsewhere.

## Use

The CLI reads DIMACS CNF from a file or standard input:

```powershell
.\build\Release\synsat_cli.exe --reduce lbd --stats input.cnf
```

`cube_search.py` also accepts `--solver synsat`. Choose the experimental clause policy with
`--synsat-reduce lbd|size|scope`; the default is `lbd`. Because the solver is incremental, it can
retain learned clauses as exact-synthesis truth rows are appended and can be interrupted by the
existing `STOP` watcher. Parallel `cube_search.py` workers each own a separate solver instance.

Run the focused checks from the repository root with:

```powershell
python -B sat-search/native/experimental_cdcl/test_synsat.py
```

The test source records the finite CNF scope, incremental and assumption queries, proof checks,
interrupt/recovery check, deletion-path stress, larger CNFs, exact four-input free-NOT cases, and
independent full-table witness check. The audit report records the current result and its remaining
limits. The C++ and Python APIs accept a learned-clause reduction interval; it defaults to 2,000,
while the stress tests lower it only to force the deletion path on small formulas.

To emit a DRUP proof for a standalone DIMACS UNSAT result, pass `--proof proof.drup`. Proof logging
must be enabled before the first solve; the API refuses to present an incomplete log if recording
starts late. In runs that use assumptions, a checker must be given the base CNF plus those
assumption literals as unit clauses. SAT assignments still need the project's independent circuit
evaluator; an UNSAT answer should be independently proof-checked before it is treated as evidence.

## Current limits

This is a research baseline, not a replacement for CaDiCaL/Kissat. It uses watched literals, first-
UIP learning, VSIDS-style activity, phase saving, geometric restarts, and learned-clause deletion.
It does not yet implement preprocessing, inprocessing, XOR reasoning, proof-format validation,
parallel search, advanced restart schedules, or solver-specific optimizations from competition
engines. Keep scope reduction opt-in and compare policies at matched seeds, caps, memory, and held-
out instances. Do not use its status as a verified result without independent witness or proof
checking.

## Research basis

The SAT Competition 2026 solver descriptions report useful directions rather than proofs of
universally superior methods. The CaDiCaL/Kissat description says Kissat SC2026 changed its main
learned-clause usefulness metric from LBD to clause size while retaining permanently protected
small critical clauses (Proceedings, p. 15). An EDA Kissat description uses an early length-by-LBD
histogram to choose between clause-management and branching configurations (p. 17–18). These
observations motivate keeping LBD and size as separate baselines. SynSat conservatively protects
learned clauses of length at most two; the proceedings do not specify that exact cutoff. They do
not establish that either policy wins on our exact-synthesis formulas.

The proceedings also describe multi-armed-bandit selection between VSIDS and CHB and predictive
trail truncation around heuristic switches (pp. 18, 21). SynSat currently has only VSIDS-style
branching and restarts to the assumption level, so those mechanisms are future research rather than
drop-in changes. The next useful measurements are per-instance length/LBD and circuit-role
histograms, followed by held-out selection tests. The proceedings identify themselves as
non-peer-reviewed solver and benchmark descriptions; treat the reported techniques as leads to
reproduce, not established guarantees.
