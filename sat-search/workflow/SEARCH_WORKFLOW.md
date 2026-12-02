# Search workflow

Load this file when the bottleneck is finding a circuit, witness, certificate, or computational
exclusion. Runner commands and manifest formats are in [README.md](README.md). The rules in
[AGENTS.md](../../AGENTS.md) still apply.

## Shrink the search before spending more compute

Try these before raising a time limit: analytical lower and upper bounds, normal forms, essential
inputs, sharing allowance and excess, symmetry and canonicalization, reader and fan-out limits,
support restrictions, partial-label structure, dynamic programming, regional decomposition,
incremental SAT, certificate completion, and alternative encodings or solver portfolios.

For complete monotone targets in a monotone circuit basis, test encoding
only minimal true and maximal false assignments. The
[truth-table frontier helper](../experiments/monotone_frontier.py) checks
the table's monotonicity and computes both sets. Every positive input is
above a minimal true row and every negative input is below a maximal
false row. In a monotone circuit this forces the correct output on the
whole table. The same argument covers required monotone internal signals
that must vanish on false inputs. Keep independent full-input witness
evaluation and compare with the existing encoding on matched budgets.

## Choose the solver and settings for the instance

Do this before any long run. Solver performance depends on the instance family, so no one setting
is right everywhere.

### Choose the synthesis engine before its SAT backend

For supported exact-synthesis workloads, use frozen SynSat Percy-like v1 as the first engine
baseline and Percy CEGAR+Satoko as the comparison engine. These are end-to-end synthesis results,
not CDCL-backend rankings. The measured strict-60-second NPN4 suite had SynSat solve 160/165
targets in 940.4 aggregate process seconds versus Percy's 149/165 in 1439.2 seconds. On the
10-target N5/N6 suite SynSat took 335.2 seconds and Percy 373.5, with both solving 5/10. The
72-target N5-N8 table-file suite was close in the other direction: Percy solved 41/72 in 1048.5
seconds versus SynSat's 40/72 in 1091.6. Thus SynSat is the preferred first baseline for the
measured NPN4 and N5/N6 workloads, while each new family still needs a matched pilot. See
[`benchmark-summary-strict60.json`](../../benchmarks/results/synsat/synsat_percy_frontend_parity_20261201/benchmark-summary-strict60.json)
and
[`benchmark-summary-n5n8-tablefile-cap30.json`](../../benchmarks/results/synsat/synsat_percy_frontend_parity_20261201/benchmark-summary-n5n8-tablefile-cap30.json).

A separate all-220 NPN4 run measured two SynSat profiles against paired Percy runs. With cubes
disabled, SynSat solved 192/220 and Percy 177/220; with the then-default six depth-2 cube workers,
SynSat solved 216/220 and Percy 176/220. This was one seed, a 60-second per-target cap, eight
concurrent target pairs, and up to 48 SynSat cube threads versus single-threaded Percy. Returned
circuits were independently simulated, but UNSAT budgets were not retained as proof certificates.
The auto-cube result predates the later 6/16-worker schedule and must not be attributed to it. See
the [full NPN4 record](../../benchmarks/results/synsat/synsat_percy_npn4_full_20261201/README.md)
and [adaptive worker screen](../../benchmarks/results/synsat/synsat_hard_auto_cube_policy_npn4_20261202/README.md).

Keep engine and representation effects separate. On the single comparator-07 control, the
reported SynSat budget-time sum was 2.086 seconds and Percy's full-search process time was 3.252
seconds, with the same 4-7 UNSAT / 8 SAT result and checked witnesses. In an identical-CNF replay
using the SynSat backend, the Percy-generated formula averaged 0.902 seconds and the matched-row
SynSat formula 1.191 seconds. That is evidence about the formula representation on one target;
it is not a general engine or CDCL-backend ranking. See
[`frontend-control-results.json`](../../benchmarks/results/synsat/synsat_percy_frontend_parity_20261201/frontend-control-results.json)
and
[`identical-cnf-replay.json`](../../benchmarks/results/synsat/synsat_percy_frontend_parity_20261201/identical-cnf-replay.json).

These comparisons cover complete-function free-NOT AIG workloads. For a different basis, partial
care promise, or NOT-count constraint, first check that the engine encodes exactly that model.
Do not transfer the engine ranking or an UNSAT verdict across a semantic mismatch.

1. **Classify the instance.** Note the encoding and generator (`cube_search.py` CNFs versus
   native `template_synth --dump` CNFs), the basis, the size, and the expected answer. Hunting a
   witness (expected SAT) and proving an exclusion (expected UNSAT) favor different settings.
   Note what the run needs: incremental assumptions, a working interrupt or STOP file, or a
   checkable proof (DRUP/LRAT logging costs time but turns a verdict into a certificate).
2. **Start from the closest measured configuration, with its scope stated.**
   - SynSat Percy-like v1 is the first synthesis-engine baseline for workloads covered by the
     results above; Percy CEGAR+Satoko is the paired comparison engine.
   - `cube_search.py` is a general-CNF CDCL driver, separate from end-to-end synthesis-engine
     comparisons. SynSat is its primary backend and default wherever the generated CNF and required
     interface are supported. External PySAT solvers remain available through `--solver` for
     independent validation, comparative measurements, and justified fallbacks. This strategy
     does not claim universal speed superiority. A historical 15-second matched-wall probe on one
     L-meta-1343 hard cube ended UNKNOWN for both MapleChrono (15.94 s) and MapleCM (15.50 s); it
     establishes no winner. See [`the probe record`](../results/l1343_case_b_solver_probe/README.md).
   - Other backend guidance, including CaDiCaL template runs and the earlier MergeSat3 witness
     result, applies only to its recorded encoding and workload. Reuse it only when those match.
   - Pruning flags: start from `cube_search.py --fast`. Keep `--bottleneck` off (about 4.5x more
     CPU), and add `--minimal` only after sizes G-1 and G-2 are UNSAT without it.
3. **Re-screen when the family or encoding is new or has changed.** Take two to four
   representative instances, hard ones included, since rules that are neutral on easy cases can
   pay off on hard ones. Run single-threaded with about three seeds. Run the baseline first, cap
   each challenger at max(10 s, 1.5 x the baseline time), and record "stopped-worse". Switch only
   when the gain exceeds the seed spread.
4. **Set the parallel layout and caps.** Fill up to 22 threads with independent pieces (by case,
   cube or first gate) rather than many-thread solving of one CNF; much finer static splitting
   has hurt before (about 25x). Give each job an initial timeout with a factor and a ceiling, and
   estimate memory per worker.
5. **Record the choice.** Put the solver, version, flags, seeds, caps and screen results in the
   manifest or results README, and update the topic note when a family's winner changes.

## Run batches that answer a question

- Write the question and the decision it informs in the manifest, with basis, budget, reduction
  scope, timeouts, worker and memory limits. Canonicalize whole-graph queries through the cube
  adapter. Keep the original labeling for pinned jobs, partial labels, and prescribed input roles.
- Check prior runs and topic notes first. Reused evidence keeps its original target, basis,
  budget, coverage, and grade.
- Test an improvement on a few representative instances before a whole batch. Run about three
  short fixed-budget repeats to measure noise before a long tier, and escalate only when a
  difference exceeds that spread.
- Group hard units by shared structure and bottleneck, not by name.
- Unproven pruning stays experimental and off by default. A prescreen may reject a case only on
  proof of infeasibility; an unknown result never justifies an exclusion.

Luna pins the question, budget, and stopping condition from the task scope and prior evidence, then
launches and records the batch. Sol may review a novel mathematical target or soundness question;
that review does not replace the specified checks or change the result grade.

## Theory–search–proof loop

1. Notice a pattern or conjecture, often in the instances that stay hard.
2. Challenge it with enumeration, SAT, and adversarial cases.
3. Refine the hypotheses and prove it on paper.
4. Formalize it incrementally ([PROOF_WORKFLOW.md](PROOF_WORKFLOW.md)).
5. Turn the verified theorem into a sound search improvement, checking that the implementation
   meets the theorem's hypotheses.
6. Benchmark against frozen baselines with matched limits on an idle machine.
7. Feed the remaining hard instances back into step 1.
