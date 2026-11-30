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

To enable the experimental watched-literal blocker cache for a matched run, add
`--blocking-literals`. The same option is available in the synthesis CLI and as
`SynSatSolver(..., blocking_literals=True)` in Python. The cache stores another
literal from each clause's watcher and skips loading that clause when the cached
literal is already true. It does not change the CNF or search space. It remains
off by default while broader workload and memory measurements are collected.

`cube_search.py` also accepts `--solver synsat`. Choose the experimental clause policy with
`--synsat-reduce lbd|size|scope`; the default is `lbd`. Because the solver is incremental, it can
retain learned clauses as exact-synthesis truth rows are appended and can be interrupted by the
existing `STOP` watcher. Parallel `cube_search.py` workers each own a separate solver instance.

Run the focused checks from the repository root with:

```powershell
python -B sat-search/native/experimental_cdcl/test_synsat.py
```

The test source records the finite CNF scope, incremental and assumption queries, proof checks,
interrupt/recovery check, deletion-path stress, larger CNFs, exact four-input free-NOT cases,
independent full-table witness check, and differential testing with watcher blockers on and off.
The synthesis frontend tests also validate the blocker path on an XOR minimum query and RUP-check
its below-minimum proofs. The audit report records the current result and remaining limits. The C++
and Python APIs accept a learned-clause reduction interval; it defaults to 2,000, while the stress
tests lower it only to force the deletion path on small formulas.

To emit a DRUP proof for a standalone DIMACS UNSAT result, pass `--proof proof.drup`. Proof logging
must be enabled before the first solve; the API refuses to present an incomplete log if recording
starts late. In runs that use assumptions, a checker must be given the base CNF plus those
assumption literals as unit clauses. SAT assignments still need the project's independent circuit
evaluator; an UNSAT answer should be independently proof-checked before it is treated as evidence.

## Current limits

This is a research engine, not a replacement for CaDiCaL/Kissat. It uses a dedicated binary
implication path, watched long clauses, first-UIP learning, recursive reason-graph and binary
resolution minimization, VSIDS-style activity, phase saving, geometric restarts, and learned-clause deletion.
On two selected free-NOT AIG budget-7 targets, the opt-in blocker cache reduced matched LBD solve
times by 20–48% across CEGAR and full-table CNFs (three serial repeats per formula); it is still
development evidence, and it has not yet been screened on larger-input or held-out cases.
The current work adds allocation-free timestamp LBD counting, lazy scope metadata, one-pass reason
locking during reduction, binary propagation counters, packed truth-table simulation through six
inputs, fixed output-phase elimination when row zero is cared, selectable sequential/pairwise/hybrid
exactly-one constraints, and selectable single/batch/all/adaptive CEGAR refinement. These are
implementation capabilities, not performance claims. The clause database still uses per-clause
vectors without garbage collection, restarts remain geometric or Luby, and preprocessing, XOR
reasoning, inprocessing, parallel CDCL, and tiered database
retention remain open work. Keep experimental policies measured against Percy and held-out cases.
Do not use a solver status as a verified minimum result without an independently checked witness or
proof and a soundness argument for the encoding.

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

--check-proofs (implied by --auto together with proofs) checks every UNSAT
budget's DRUP refutation in process with an independent forward RUP checker
and reports "proof_checked". The same checker runs standalone as
`synsat_drup_check CNF DRUP`. Proof runs certify every budget from --start;
they do not skip budgets below the read-set bound. The cube split joins its
threads' refutations into one proof, and the seed portfolio keeps the winner's.
LRAT output is not produced. See AUDIT_20261129.md, "Proof-producing search".

--monotone restricts gates to AND/OR with no inversions (the desk's Monotone2
basis). It refuses functions without a monotone extension and every opt-in
pruning rule. `tests/test_proof_auto.py` checks it against published monotone
minima (pequalnp note-1 and note-2).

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

The experimental `--fence-topology` mode decomposes each tested gate count into
single-output depth fences. A fence is an ordered positive composition
`[c1, ..., ch]` of the gate count with `ch = 1`; every gate at depth `d` may use
only earlier levels and must use at least one fanin from depth `d - 1`. The
search enumerates every such fence in decreasing first-layer size. Within one
level, fanin colex and operator ordering still break same-level gate symmetry;
the prefix-colex thresholds reset between levels because their fanin domains
are level-specific.

The completeness argument is for minimum, single-output circuits: remove any
gate outside the output cone, assign each remaining gate its longest-path depth
from the primary inputs, and observe that each gate has a fanin at the previous
depth. The output is the unique last-level gate. In addition, the level directly
below the root can have at most two gates: every gate at that depth must feed
the root directly to remain in its output cone, and the root has two fanins.
The opt-in `--filter-fences` enumerator skips fences with more than two gates
immediately below the root. The remaining fences still represent every minimum circuit;
the level restrictions only discard assignments that do not belong to that
fence. This argument depends on the same free-NOT, two-input AND/OR AIG model
described above; runtime gains reported for other operator bases are not
evidence of a gain here.

For example:

```powershell
.\build\Release\synsat_synth_cli.exe --n 4 --tt 0x0697 --start 3 --max 8 `
  --truth-table-ops --prefix-colex --fence-topology
```

The CLI reports each solved `(budget, fence)` and a per-budget aggregate. The
aggregate's `fences_attempted` count excludes the structurally impossible
penultimate layers filtered above.
`--fence-workers N` solves independent fences concurrently; it defaults to one.
When `--proof-prefix` is enabled, each UNSAT fence writes its own `.cnf` and
`.drup` file so that distinct topology-family obligations can be checked
separately. The mode is opt-in and has no measured performance claim yet. The
focused test checks all two-input truth functions, parallel witness search, a
multi-fence three-input majority search, and RUP/DRUP proofs for several UNSAT
fences.

## Recent implementation options

The synthesis CLI accepts `--cardinality sequential|pairwise|hybrid|native`. Pairwise adds every pairwise exclusion clause and no sequential auxiliary variables; hybrid uses pairwise when the selector domain is at most `--pairwise-threshold` (default 8), then uses sequential counters. Native mode propagates at-most-one selector groups directly and creates binary implication reasons lazily. It is used only without proof or CNF tracing; proof and trace runs expand the same constraints to explicit pairwise clauses. When `--prefix-colex` is requested, fanin selectors retain the sequential prefixes required by that encoding.

`--cegar-refine single|batch|all|adaptive` selects how many failing assignments are added after a candidate is rejected. `--cegar-batch N` sets the batch cap for batch and adaptive modes. Single-row refinement remains the default. `--no-clause-minimization` disables the new learned-clause minimizers for ablation; minimization is enabled by default. The native stats report binary visits, binary implications, learned clause literals before minimization, and removed literals.

`--factored-mux` selects an alternative SSV row encoding. It connects selected fanins to shared per-gate arguments and constrains the operator once per row, rather than repeating operator semantics under every fanin selector. It is opt-in; the current regression exhausts the complete two-input minimum table and checks returned witnesses, but no runtime advantage has yet been measured.

The regular SSV encoding is already a shared-node DAG skeleton: each gate selects
two inputs from primary inputs and all earlier gate outputs, and every later
gate may reuse a gate output. The `pairs_` and operator selectors define the
skeleton; row simulation variables constrain its behavior. There is not a
separate tree-only encoding because that would change the circuit search space.

`--operator-order native|percy|none` selects the ordering used to break
permutations of same-fanin gates. Percy AIG primitive order is AND,
`~A&B`, `A&~B`, OR; SynSat's internal operator IDs swap the middle two, so the
Percy option applies that rank map in both one-hot and truth-bit encodings.
`--no-all-steps-used`, `--no-colex-fanins`, `--no-operator-order`,
`--no-basic-and-absorption`, and `--no-basic-or-absorption` independently turn
off the corresponding minimum-search reductions for ablations. The two basic
forbidden patterns encode only the identities `AND(AND(x,y),x/y)=AND(x,y)` and
`OR(OR(x,y),x/y)=OR(x,y)`; `--no-basic-noreapply` disables both together.

Simulation variables are preallocated for all cared rows by default and stay
out of the branching heap until their row is added. Use
`--dynamic-simulation-vars` for the previous on-demand allocation policy.
`--cegar-replay 1,2,3` makes the listed cared rows the initial CEGAR schedule;
after the supplied schedule is consumed, the configured row selector resumes.
Each budget record prints the actual `cegar_rows` and selected counterexamples.
`--trace-cnf PREFIX` writes a baseline CNF and the cumulative CNF after each
row insertion (`PREFIX.kK.roundNNNN.rowR.cnf`). Clause insertion can be
reordered within the structural batch and each row batch with
`--clause-order original|short-first|long-first|lexicographic`; proof exports
use the same order as the solver.

The CDCL API exposes `set_initial_variable_order` (creation, reverse creation,
or synthesis-role priority), `set_initial_polarity`, and an unminimized
`assumption_core()` for UNSAT assumption calls. Native at-most-one reasons are
internal and are not proof certificates; proof mode uses their explicit CNF
expansion instead. Residual-function memo keys for at most four remaining
inputs now canonicalize the whole partial specification under input
permutations/phases and output phase. This is sound because those transforms
preserve free-NOT AIG size. The opt-in `--residual-frontier` bound combines
recursive lower bounds for every restricted cofactor with the reader-frontier
inequality below. It is a safe lower bound, not an exact residual-complexity
algorithm or a formally checked proof.

## Mathematical pruning options

`--prune-output-canalization` removes final-gate fanin selectors that cannot implement the target because the target has no constant cofactor in that input. For partial-care targets, the option prunes only when both fixed-input restrictions are demonstrably nonconstant on cared rows. The filtered pair domain retains original pair ranks so colex ordering remains sound.

`--cofactor-reader-caps --reader-subsets N` adds sound upper bounds on how many distinct gates may read every primary-input subset up to size `N` (clamped to the input count). It uses `max(0, essential_support - 1)` as a residual lower bound for every cofactor and an exact combination encoding when its estimated size is at most 20,000 clauses. `--residual-frontier` enables the same cut-reader caps but computes each restricted-function lower bound with the recursive gate-elimination routine and the small-function bound tables. For a subset `S`, its constraint is `R(S) <= k - max_a L(f|S=a)`, where `R(S)` counts gates with a selected fanin in `S`. Use `--reader-subsets N` to extend the maximum subset size; the default is one. `--essential-input-coverage` requires every care-essential input to appear in a selected gate fanin.

`--signed-paths` tracks positive and negative dependency reachability through the selected topology and operator polarities. A target input with both positive and negative sensitivity on cared rows must have both corresponding path polarities to the output. This target-derived constraint is opt in and is checked by the exhaustive two-input and partial-care frontend tests.

These constraints are opt in. `SYNSAT_MATHEMATICAL_PRUNING_20261129.md` gives the derivations, the proof checking scope, and early Percy comparisons. On the sampled five-input target, paired reader caps improved one SynSat run; output pruning and the combination did not. Signed paths have correctness coverage on small exhaustive cases but no performance comparison yet. Do not infer a general speedup from those runs.
