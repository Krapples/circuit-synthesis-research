# SynSat/Percy frontend parity investigation

## Pinned target and observed gap

The target is `comparator-07`, five inputs, truth table `0xfffefef8`, fixed budget `k=7`,
free-NOT AIG semantics. The tracked report
[`SYNSAT_NEXT_IMPLEMENTATION_20261129.md`](../../../archive/synsat/SYNSAT_NEXT_IMPLEMENTATION_20261129.md) records the
exact Percy CNF as 467 variables and 16,020 clauses with 11 CEGAR rows, and the SynSat CNF as
532 variables and 12,288 clauses with 14 rows. Across three backends, Percy's CNF took about
10.0x less time for SynSat, 10.6x less for CaDiCaL, and 16.4x less for plain Satoko. Backend
replays on a fixed CNF do not show a comparable solver-only gap. This local checkout does not
contain the report's `sat-search/results/synsat_core_followup_20261129/` directory, CNFs, proof
manifests, or raw row logs, so their hashes and row sequences could not be independently checked
in this step.

The pinned Percy source at `external/percy` is revision
`3931696479a01d0065c84b3089b4fce52b7731fc`, as specified in
[`sat-search/baselines/VERSIONS.md`](../../../sat-search/baselines/VERSIONS.md). Source inspection establishes these
frontend properties:

- Its AIG encoder allocates fanin selectors first, then cardinality circuit state, then row
  simulation variables (`include/percy/encoders/aig_encoder.hpp`, `create_variables`).
- Each gate has exactly one selected fanin pair. Percy uses its saturating cardinality circuit
  with `C=1` (`include/percy/encoders/aig_encoder.hpp`, `create_cardinality_constraints`; the
  recurrence and clauses are in `include/percy/sat_circuits.hpp`).
- Its AIG encoder conditionally adds `alonce`, colex, and symmetric-input clauses. Its generic
  `noreapply` setting is disabled for AIG by the driver; the local driver's `--nosym` switch turns
  off alonce, noreapply, colex, lex-function, and symvar together.
- SynSat's closest current selectable control uses truth-table operator bits, Percy operator rank,
  colex fanins, all-steps-used, symvar, no basic no-reapplication, sequential exactly-one fanin
  selection, dynamic simulation variables, single-row CEGAR refinement, and no cross-budget row
  reuse. This is a Percy-like ablation control, not frontend parity: the cardinality circuit,
  operator/selector variable order, clause emission, and row sequence still differ.

## Reproducible local control

With the current `synsat_synth_cli.exe`, this command completed the fixed-budget UNSAT query:

```powershell
synsat/build/Release/synsat_synth_cli.exe `
  --n 5 --tt 0xfffefef8 --start 7 --max 7 --seed 1 `
  --cegar-order first --initial-rows 1 --cegar-refine single `
  --cardinality sequential --operator-order percy --truth-table-ops `
  --colex-fanins --no-basic-noreapply --symvar --dynamic-simulation-vars `
  --time-limit 30
```

Observed: UNSAT at `k=7`, 31 CEGAR rows, 669 variables, 27,742 clauses, 67,597 conflicts,
4,116,505 propagations, and 0.319 seconds. This one result confirms the flags are accepted and
the target is executable; it is not a timing comparison. In particular, its row sequence was not
matched to Percy and it did not reproduce the old 14-row SynSat run.

The recovered artifacts are under
[`synsat_percy_frontend_parity_20261201`](synsat_percy_frontend_parity_20261201).
The Percy driver now supports `--dump-final-cnf` and `--capture-cegar-rows`. On the fixed `k=7`
query it produced the ordered rows `[1,3,4,9,8,2,10,17,16,18,24]`, the expected 467-variable,
16,020-clause CNF, and an UNSAT result. Its SHA-256 is
`11d894b59f52934331f2d70f143797644edb5d2396fd2b62e3f29fb3f4e9f358`.

With those exact rows replayed and automatic cube splitting disabled, SynSat produced an UNSAT
CNF with 529 variables and 12,553 clauses. The exact CEGAR run took 0.683, 0.701, and 0.703 s;
each run used 39,830 conflicts and 2.171 million propagations. Percy, with the same row sequence,
took 1.689, 1.793, and 1.700 s; each run used 40,835 conflicts and 1.355 million propagations.
This single target indicates that the Percy-like SynSat control closes the large end-to-end gap
for this CEGAR sequence. The timing comparison is preliminary; it uses one target and one machine,
and Percy performs 11 separate solve calls while SynSat maintains one incremental solver.

The same SynSat backend replayed each exact final CNF three times, serially. Percy-formula times
were 0.909, 0.896, and 0.902 s (median 0.903 s); SynSat-formula times were 1.220, 1.189, and
1.163 s (median 1.189 s). The Percy formula is about 1.32x easier for this backend in the
reconstructed control, rather than the approximately 10x difference reported for the earlier
SynSat formula. Every replay returned UNSAT. SynSat's DRUP proofs for both final CNFs pass the
in-repository checker. This localizes the remaining difference in formula structure and shows
that the previous large gap is not inherent to the current backend or unavoidable for SynSat.

The unforced SynSat control selected 12 rows and solved in 0.800 s, so its row selection is close
to Percy on this target. In the separate complete search from `k=4` through `k=8`, Percy found and
verified an 8-gate witness in 3.252 s total; SynSat found an 8-gate witness after refuting the four
smaller budgets, with 2.086 s summed across reported budget times. The four SynSat below-minimum
budget artifacts were subsequently proof-checked; a cross-family screen follows below.

An early control attempt accidentally left SynSat's default automatic cube split enabled. It
reported 31 aggregate rows and is excluded from the matched single-solver comparison. The
reproducible command now explicitly passes `--cubes 0`; CEGAR tracing also disables the automatic
cube split, which is why the first traced run matched the 11-row sequence.

The user requested disabling SynSat's predicted-time early stop. For the transfer screen, the
runner omits `--time-limit` and enforces a 30-second cap with an outer subprocess timeout. The
graph target then completed instead of returning `UNKNOWN` after the predictor rejected the
next budget.

### Cross-family transfer screen

[`sat-search/experiments/frontend_transfer_screen.py`](../../../sat-search/experiments/frontend_transfer_screen.py) ran
Percy CEGAR + Satoko and the single-worker Percy-like SynSat profile serially on three complete
five-input functions. They were new to this step's tuning but came from the repository's existing
corpus, so this is a cross-family transfer check, not a newly collected held-out corpus. Full
budget counters and witnesses are in
[`transfer-screen-no-prediction.json`](synsat_percy_frontend_parity_20261201/transfer-screen-no-prediction.json).

| Family / target | Percy CEGAR + Satoko | SynSat Percy-like control |
|---|---:|---:|
| Read-once / `read-once-07` | 4 gates, 0.010 s process; Percy reports verified | 4 gates, 0.013 s process; independent truth-table check passes |
| Hypergraph / `hypergraph-07` | 7 gates, 2.720 s process; Percy reports verified | 7 gates, 5.104 s process; independent truth-table check passes |
| Graph / `graph-01` | 8 gates, 27.225 s process; Percy reports verified | 8 gates, 8.154 s process; independent truth-table check passes |

Each arm solved all three minimum searches under the external cap. SynSat's budget-by-budget
UNSAT statuses in these cases are solver verdicts without DRUP artifacts; comparator-07 remains
the proof-checked example. The control transfers strongly on graph-01, loses on hypergraph-07,
and is close on read-once-07. This is one run per target from an existing corpus, not a general
performance claim. The results argue for broader held-out testing and per-family ablations.

## Current experimental design and open work

Run each treatment separately, preserving a frozen source/target manifest:

1. Same exported CNF, replayed by SynSat, CaDiCaL, and Satoko: backend attribution only.
2. Same ordered row sequence and target/budget, with one frontend factor changed: operator
encoding; fanin/variable allocation; cardinality; symmetry/no-reapplication; row order and
counterexample selection; incremental reuse; propagation clauses. Apply the SynSat runtime cap
externally during these ablations to avoid predictive early stops.
3. Full synthesis runs on comparator-07 and diverse held-out five-input targets, reporting rows,
   variables, clauses, conflicts, propagations, runtime, solved count, and independently checked
   witness/proof status.

Do not call the frontend Percy-equivalent until selector domains, each emitted clause family,
cardinality state, variable map, initial rows, and full ordered row sequence are matched or the
remaining differences are itemized. Full parity likely requires an explicit Percy-compatible
cardinality circuit and variable allocator in the SynSat frontend.

## Mathematical candidates from fresh Sol

Sol suggested two semantics-preserving additions to test after the frontend controls are in place:

1. For each active row, gate output value, and operator, add a support clause requiring the selected
   fanin pair to be one of the pairs that can produce that value. The key soundness obligation is
   complete enumeration of feasible fanin values and correct polarity handling. A sign-blind
   implementation fails on `!x0 AND x1` at row `01`.
2. Add fanin-position capacity cuts for a set of required source signals: if each source must be
   read, at least that many fanin positions across all gates must select members of the set. The
   channel to the existing one-hot selectors and essential-input justification need formal and
   exhaustive small-case checks. One source set test must allow a single consumer to read two
   distinct members, e.g. `g3 = g1 AND g2`.

Both are proposals, not reviewed integrations. Preserve the exact baseline and test these separately
only after source-to-source frontend differences have a controlled explanation.

## Environment and reproducibility gap

The Percy source was cloned at its pinned revision. Its `kitty` submodule checkout was missing;
the pinned archive was restored locally. The Percy executable built successfully using the
documented build script with 64-bit ABC definitions (`/DNT64 /DABC_USE_STDINT_H=1`); the earlier
crash came from compiling ABC's pointer-size type as 32-bit. Exact-CNF replay artifacts have now
been regenerated. Exact Percy cardinality and variable-allocation parity, single-factor
ablations, and a genuinely held-out corpus remain open.

## Frozen baseline and expanded strict-cap comparison (2026-12-01)

The Percy-like SynSat control is preserved as **Percy-like v1** in
[`sat-search/experiments/percy_like_benchmark.py`](../../../sat-search/experiments/percy_like_benchmark.py). Its flags are
frozen in each manifest: first-row CEGAR, one initial row, single-row refinement, sequential
exactly-one fanins, Percy operator rank and truth-table operators, colex fanins, SymVar, all steps
used, no basic no-reapplication, dynamic row variables, and cubes off. SynSat receives no
predictive `--time-limit`. The fixed start budget is 1 gate; NPN4 ceilings are 12, n=5 ceilings 16,
and n=6 ceilings 24. This preserves exact free-NOT two-input AIG semantics.

The final NPN4 run covers all 165 nonconstant canonical classes in the frozen clean corpus
(support sizes 2, 3, or 4). The cross-family set has five five-input and five six-input targets:
comparator, parity, read-once, graph and hypergraph at n=5; exactly-k, threshold, graph and two
hypergraph cases at n=6. Percy uses its internal 60-second CEGAR+Satoko limit; SynSat has a strict
60-second outer process kill. The NPN4 sweep used eight workers and the n=5/6 sweep used four,
within a 24-logical-CPU, 68.6-GB RAM machine. One seed per target is retained because repeated
pilot runs under the frozen `first` row policy yielded identical CEGAR traces and witnesses.

The aggregate in the next table is the sum of per-target process times, not elapsed machine wall
time. Every returned Percy and SynSat circuit was independently simulated on the complete truth
table. The UNSAT budget statuses are solver verdicts; no DRUP proof was requested for these sweeps.
The algorithm limits are both 60 seconds; Percy enforces its cap internally with five seconds of
wrapper cleanup grace, while SynSat is killed at a strict 60-second external cap.

| Workload / treatment | SAT witnesses | UNKNOWN/TIMEOUT | UNSAT budget calls | SAT budget calls | Aggregate process seconds |
|---|---:|---:|---:|---:|---:|
| NPN4 Percy CEGAR+Satoko | 149/165 | 16 | 905 | 149 | 1439.16 |
| NPN4 Percy-like v1 | 160/165 | 5 | 595 | 160 | 940.38 |
| NPN4 + `--complexity-bounds` | 159/165 | 6 | 61 | 159 | 971.37 |
| NPN4 + `--constructive` (includes complexity bounds) | 160/165 | 5 | 61 | 160 | 808.83 |
| n=5/6 Percy CEGAR+Satoko | 5/10 | 5 | 34 | 5 | 335.22 |
| n=5/6 Percy-like v1 | 5/10 | 5 | 34 | 5 | 335.22 |
| n=5/6 + `--complexity-bounds` | 5/10 | 5 | 2 | 5 | 324.88 |
| n=5/6 + `--constructive` | 5/10 | 5 | 2 | 5 | 320.10 |

On NPN4, the complexity-bound run made 534 fewer explicit UNSAT budget calls in aggregate, but
the runner did not instrument each omitted budget's lower-bound reason. Its summed process time
was 3.3% higher and it produced one fewer SAT result. Treat this as a negative timing result for
this configuration despite the reduced UNSAT-call count. With the same bounds enabled, constructive
synthesis returned 144 checked witnesses without SAT solver calls (67 enumerated-library, 75
supplemental-library, one cofactor-Davio and one cofactor-Shannon); 16 other witnesses came from
the solver. This reduced summed process time by 14.0% relative to Percy-like v1, with the same
160/165 solved count. Existing verified baseline labels agree with the returned sizes where those
labels are available. Fewer UNSAT calls are not certified budget exclusions; the proof status of
omitted budgets was not exported in these runs.

On n=5/6, the v1 profile solved the same five targets as Percy. The SAT witness-search weakness on
`hypergraph-07` is addressed by the general cofactor constructive path: it returned a 7-gate
witness in 0.0122 seconds, with zero solver conflicts, versus 5.167 seconds for v1 and 3.078
seconds for Percy on the strict-cap rerun. Recursive cofactor implication also returned that target
at 7 gates in 0.0107 seconds. It additionally found a 9-gate checked witness for `hypergraph-03`
at n=6 in about 0.015 seconds, where both v1 and the nonrecursive constructive variant timed out.
This is promising evidence on two hypergraph targets, but does not establish recursive methods'
benefit on other function families. The broader nonrecursive constructive path also produced
witnesses on comparator and read-once targets. The other four hard cases (parity-5,
exactly-3-of-6, hypergraph-08, threshold-6-4) remain UNKNOWN at the 60-second cap for all tested
treatments.

The existing `--cofactor-reader-caps --reader-subsets 2` option was tried on `hypergraph-07` and
`graph-01`: the former improved from 5.17 to 4.32 seconds, while the latter regressed from 8.51 to
9.49 seconds. This two-target single-run result is mixed; keep the option disabled in the baseline.

Full data, counters, witnesses, target manifests and binary hashes are in
[`synsat_percy_frontend_parity_20261201`](synsat_percy_frontend_parity_20261201).
[`benchmark-summary-strict60.json`](synsat_percy_frontend_parity_20261201/benchmark-summary-strict60.json)
is generated by `sat-search/experiments/summarize_percy_like_benchmark.py`. Initial n=5/6 artifacts with an
outer 65-second allowance and a rejected short-hex Percy input pilot are preserved with
`-loose65-pilot` or `-invalid-percy-hex-pilot` in their names; they are not used in the strict-cap
table above. No Lean source changed in this step.

### Remaining general structural cuts

Fresh Sol proposed signed no-reapplication and fanin-position capacity cuts, plus structural phase
hints and cofactor reader-capacity constraints. These were reviewed as proposals, not integrated
changes. The existing cofactor reader-capacity option has only the mixed two-target result above.
Next, test Sol's signed no-reapplication patterns against the pinned encoder clauses, then
benchmark one cut at a time on the strict NPN4 and five/six-input manifests before considering a
default change.
