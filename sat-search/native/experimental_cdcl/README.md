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


## C++ exact AIG synthesis frontend

synthesis.cpp adds an in-process SSV encoder on top of the SynSat CNF API.
It supports complete and partial truth tables, all-used gate chains, colexicographic
fanin order, operator order, and the adjacent AND/OR no-reapplication clauses.
Rows are added incrementally: after each SAT model, the frontend evaluates the
whole care set and adds a violated assignment as a CEGAR counterexample.

The minimum_aig API searches budgets upward from a caller-supplied proved lower
bound. It detects constants and literals directly at size zero. The optional
full_no_reapplication clauses are minimum-preserving and belong only in this
increasing minimum search. Do not use them to answer arbitrary exact-size or
pinned-prefix questions. The current CLI is deliberately limited to at most six
inputs because its truth table is passed as a 64-bit hexadecimal value; the C++
API accepts row vectors through 16 inputs.

Build with the documented Visual Studio CMake path, then invoke:

    .\build\Release\synsat_synth_cli.exe --n 2 --tt 0x6 --start 1 --max 3 --initial-rows 1

Truth-table bit t is the function value at assignment t, where input i is bit i
of t. For a partial function, pass --care HEX; a set care bit means that row
must match. --start must be a proved lower bound for every nontrivial function
in the run. --proof-prefix PATH writes a final CEGAR-expanded DIMACS file and a
DRUP proof for each UNSAT budget. The checker must receive that final CNF
because it includes the rows added during refinement.

Run the C++ frontend integration check after building:

    python -B sat-search/native/experimental_cdcl/test_synthesis_frontend.py

It checks the two-input XOR minimum (three AIG gates), independently simulates
the returned circuit, confirms that CEGAR adds rows beyond its initial sample,
and RUP-checks both below-minimum proofs. The C++ encoder is computationally
checked on this finite target; its general soundness remains an open proof
obligation.



The CLI accepts --seed for reproducible CEGAR refinement paths. The baseline
harness exposes this implementation as opt-in tools, leaving the historical
default tool set unchanged:

    python sat-search/baselines/run_baselines.py file:<targets.jsonl> out.jsonl --tools synsat-ssv,synsat-ssv-full,synsat-ssv-truth-table-ops,synsat-ssv-truth-table-ops-prefix-colex,hybrid-synsat-ssv,hybrid-synsat-ssv-full --deadline 60 --workers 1

Set SYNSAT_SYNTH_CLI if the built executable is outside the default CMake build
directory. Set SYNSAT_SYNTH_SEED to select the CEGAR row/counterexample seed.

The experimental `--truth-table-ops` flag represents each normalized gate
function by its outputs on local rows 1, 2, and 3. Four clauses constrain those
bits to the same four AIG operators as the default one-hot encoding. It reduces
structural and row-simulation clauses while preserving the one-hot encoding as
the default. This encoding follows Percy SSV's operator truth-bit representation,
with an AIG-specific constraint on the allowed triples ([pinned Percy encoder](https://github.com/whaaswijk/percy/blob/3931696479a01d0065c84b3089b4fce52b7731fc/include/percy/encoders/ssv_encoder.hpp)).
On the single non-held-out `npn4-0116` development target, seed 11,
the k=7 UNSAT query used 10,817 clauses and 5.08 seconds versus 18,005 clauses
and 7.07 seconds for one-hot; both timed out at k=8 under the 10-second cap.
Treat this as computationally tested evidence on one target, not a general
performance claim. The matched records are in
`sat-search/results/synsat_cpp_percy_screen_20261128/`.

The opt-in `--prefix-colex` implementation reuses the sequential exactly-one
prefix variables for fanin-pair selectors. Those bits encode whether the
selected pair rank is at most each threshold, so each later gate needs one
implication per earlier threshold to preserve nondecreasing colex rank. This
replaces the pairwise inversion clauses without adding variables; the existing
pairwise implementation remains the default. With truth-bit operators on the
same single `npn4-0116`, seed-11 screen, budget 7 used 9,523 clauses and 4.21
seconds versus 10,817 clauses and 4.45 seconds for pairwise colex; conflicts
fell from 85,005 to 80,286, while peak memory increased from about 65.1 MB to
69.9 MB. The two runs can add different CEGAR row assignments even with equal
row counts; the fixed-row majority regression separately isolates the clause
reduction. Both timed out during budget 8. This is computationally tested on one
non-held-out target; broader runtime and memory effects remain open. The
matched raw records and metadata are in
`sat-search/results/synsat_cpp_percy_screen_20261128/`.
