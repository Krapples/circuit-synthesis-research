# Circuit Synthesis Quick Reference

*Updated December 2, 2026*

The project uses exact synthesis and analytical lower bounds to study small Boolean circuits. The
latest cross-family benchmark shows that frontier bounds transfer beyond graph functions, including
to 3-uniform hypergraphs. The main open shard is L-meta-1343 at size 19.

This page is an index. Each result, with its exact scope and grade, lives in the linked topic note.
Bounds hold only in the basis named; do not transfer them between bases.

## Solver strategy

For applicable general-CNF research searches, SynSat is the primary backend; `cube_search.py` now
defaults to `--solver synsat`. Use external solvers explicitly for comparative measurements,
independent validation, or a justified fallback. This is the repository's research strategy, not a
claim of universal performance superiority. Select settings for the exact instance family before a
long run; keep circuit-search pruning rules separate from CDCL backend configuration. See the
[search workflow](sat-search/workflow/SEARCH_WORKFLOW.md#choose-the-solver-and-settings-for-the-instance)
and the [SynSat reference](synsat/README.md).

The separate all-220 NPN4 screen found 192/220 with cubes disabled and 216/220 with the then-default
six-worker, depth-2 auto split, versus 177/220 and 176/220 for paired Percy runs. Returned circuits
were independently simulated; no SAT proof logs were retained, and the run was one seed with
unequal aggregate thread counts. The later 6/16-worker schedule matched fixed 16 workers on five of
eight selected hard targets; true depth 3 lost one target under a temporary proof-free cap. These
are computational screens, not formal minima or broad performance claims. See the
[benchmark index](benchmarks/README.md) and [SynSat reference](synsat/README.md).

## Desk steps: strongest result and open endpoint

Full statements: [desk step results](sat-search/NOTES_DESK_STEPS.md).

| Step | Strongest checked result | Open |
| --- | --- | --- |
| L-meta-20754 | Lean: 8-gate witness on all 25 promised pairs; 7 gates impossible in the exact repository model | — |
| rect46/rect45b templates | Solver verdicts (no certificates): 24 UNSAT at budget; tree-DP closes 11 more; all 20 rect45b unreachable at budget | rect46 22162, 22172 at size 12 |
| L-meta-5020 | Lean: false restriction at the two-reader input saves four gates or leaves one of two reader patterns | [submitted reduction](https://github.com/open-goat/pequalnp-proofs/pull/22538) |
| L-meta-9791 | Lean: 54-gate witness; nine-star prefix suffix needs ≥ 9 more gates | 53-gate budget |
| L-meta-5258 | Budget excluded within same-side pinned prefixes leaving two or three stars | unrestricted sub-63 |
| L-meta-9748 | Lean: monotone minimum 23 | unrestricted counted-NOT budget |
| L-meta-4653 | Lean: uniform 40 lower bound; 104 when marked centres induce a forest | unrestricted 104 |
| L-meta-4081 | Lean: edge-charge inequality; structural SAT excluded counterexamples through 12 gates | sizes 13–21 timed out |
| L-meta-7893 | Lean: 20-gate circuit, optimal with separate star covers | 19-gate limit |
| L-meta-11869 | Upstream Lean (`L_meta_11869.lean`, open-goat commit 941c42fc9, 2026-11-26): monotone size ≥ 21, so budget 20 is refuted; our earlier computational bound was 17; Lean upper bound 30 | monotone sizes 21–29 |
| [L-meta-124788](sat-search/results/pequalnp/L-meta-124788/README.md), [parallel proof ablation](sat-search/results/pequalnp/L-meta-124788/synsat-parallel-proof-ablation-20261202.md) | Lean: 17-gate one-NOT circuit on the six-by-six one-hot table | Exclude circuits of size ≤ 16; minimum remains open; k=9 SynSat run timed out UNKNOWN |
| L-meta-2216 | Lean: 62-gate construction; 62 lower bound for single-level graph-output cone | budget 61 |
| L-meta-16102 | Lean: 8-gate monotone construction; ≥ 8 binary gates even with free NOTs; excess-3 core shards DRUP-checked UNSAT | posted statement false on this evidence; no PR possible |
| L-meta-17889 | Lean: posted statement is false (K_{2,2} counterexample; the 4-cycle-free hypothesis was dropped); released | no refute twin; no PR possible |
| L-meta-4874 | Lean: 28-gate circuit; 28 lower bound in factorized star-cover form | budget 27 |
| L-meta-9063 | Merged reduction; 29-gate child L-meta-17643 merged | 28-gate child L-meta-17641 |
| L-meta-3754 | Lean: clean-region accounting (`T - 1` ORs), singleton and two-overlap cases | remaining one-junk replacements, many-junk reduction |
| L-meta-1343 shard 2 | SAT through 17; ordered bound kills all 338 size-18 and 315/338 size-19 cubes | 4 continuations + 22 prefixes |
| L-meta-519, L-meta-1023 | Seven-cycle with two leaves needs ≥ 12 gates; Fano search excludes 13 AND/OR gates (weights 2–3 model) | — |

## Benchmark corpus

100 functions; certified minima for **65 of 100** monotone cases after the endpoint follow-up, and
45 NOT-enabled cases. All 45 cases certified in both bases agree. Details:
[cross-family benchmark](sat-search/NOTES_SYNTHESIS_BENCH.md),
[audit and endpoint follow-up](sat-search/NOTES_SYNTHESIS_FOLLOWUP.md),
[legacy graph results](README.md#results-so-far).

## Verified reusable bound

The local Lean model now proves that a function computed by a circuit of at most `k` AND/OR/NOT
gates has at most `k + 1` essential inputs, in both counted-NOT and monotone bases. A sharper
circuit-specific theorem bounds essential inputs by one plus the circuit's binary-gate count;
unary NOT gates do not increase that budget. For `r` outputs of one circuit, the union of their
essential inputs is at most `r` plus the binary-gate count. The proof uses backward support
propagation over the output frontier. This is a local formal bridge for the known support-minus-one
lower bound. A weighted-cost corollary now multiplies each support deficit by any common lower cost
for binary gates, allowing unequal AND and OR costs and arbitrary nonnegative NOT costs. This is a
formal lower bound; it has not been integrated into SynSat pruning. A read-closed wire-set theorem
further bounds the essential-input union of designated outputs by their number of distinct wires
plus only the AND/OR gate outputs in their dependency-closed set; the former global multi-output
bound follows by taking all wires. Its replay found zero violations over 709,025 two- and
three-output sets, and its added validation pass costs 10.8% median wall time on the 683-circuit
corpus. This is checker overhead, not solver speedup. See
[the essential-input support note](sat-search/NOTES_ESSENTIAL_SUPPORT_BOUND.md).
The native multi-output synthesizer now has an opt-in essential-support hypergraph component bound
`|V| - components`, sound for shared fan-in-two circuits by a weak-connectivity edge count. In a
three-repeat six-input regression across five families and both bases, all 30 cases per mode solved;
the rule excluded 36 budget calls, reducing SAT calls from 42 to 6 and conflicts from 8,574 to
4,221. Aggregate process time fell from 0.617 s to 0.346 s, but this small corpus is exploratory.
See [the component-bound note](research/theorems/synsat/NOTES_ESSENTIAL_COMPONENT_BOUND.md).

## Prioritized improvement backlog

1. **Structural mathematics and transformations:** prioritize reusable bounds, gate-elimination
   lemmas, reductions, and complete-function FPT progress, preserving the exact model and evidence
   grade in each result record.
2. **SynSat encoding and search:** use SynSat as the primary general-CNF research backend where
   applicable, and close the measured synthesis frontend gap with Percy through matched encodings,
   identical-CNF controls, matched CEGAR rows, and full synthesis runs. Isolate operator and fanin
   encoding, cardinality, symmetry, no-reapplication, row selection, incremental reuse, and
   propagation before attributing gains to CDCL. Add certified bounds, constructive uppers, and
   regional decomposition one at a time.
3. **Formal verification and certificates:** connect checked SAT lower-bound artifacts to reusable
   Lean checkers, keeping solver verdicts distinct from checked witnesses, checked certificates,
   and formal proofs.
4. **PEqualNP family automation:** use the active target and difficult exact CNFs to expose SynSat
   weaknesses, then add sound handlers for problem families not covered by the small synthetic
   dispatcher. Use the structural bounds and constructive transforms as independent preflights.
5. **General reusable bounds:** use verified support, weighted-cost, and component bounds as
   preflights; pursue additional generalizations only to address a measured research obstacle or a
   substantial reusable result.
6. **Workflow:** acquisition is currently paused by the official desk while submitted proofs are
   merged, with a 1,800-second retry interval. On this Windows host, the `bash` command resolves to
   unavailable WSL; the installed Git for Windows Bash successfully runs the official script. Keep
   the fork synchronized and use that supported shell when the queue reopens.

## Topic notes

## Literature knowledge base

Prior-art summaries, source review grades, bibliography and deterministic retrieval live in
[knowledge/](knowledge/README.md). Start with its [topic index](knowledge/TOPIC_INDEX.md) and use
`python knowledge/search.py <terms...>` for bounded local retrieval. The reviewed batches cover
[certificate and communication results](knowledge/papers/certificates-communication.md),
[circuit complexity foundations](knowledge/papers/foundations.md), and
[synthesis and parameterization](knowledge/papers/synthesis-fpt.md); SAT proof and formalization
coverage is partial, with a focused review of the recent binary-encoded 3-SAT lower bound in
[knowledge/papers/binary-encoded-3sat.md](knowledge/papers/binary-encoded-3sat.md). Remaining topics are tracked in its
[research frontier](knowledge/RESEARCH_FRONTIER.md).

Each note ends with a "Quick-reference summary" table of its headline results.

| Note | What it covers |
| --- | --- |
| [NOTES_DESK_STEPS](sat-search/NOTES_DESK_STEPS.md) | Per-step statements, scopes and evidence links for the table above. |
| [NOTES_THEORY_RESULTS](sat-search/NOTES_THEORY_RESULTS.md) | L-clb-036 degree bound, quadratic witness lookups, sparse routing, cubic cluster, Andreev projection, SAT weight slice, coupled first-gate audit, fork mode cores. |
| [NOTES_SIGNED_MODULES](sat-search/NOTES_SIGNED_MODULES.md) | Signed regional bounds, provider-first projection, regional and phase-first completion, certificate prescreen, padding. |
| [NOTES_FIRST_LAYER](sat-search/NOTES_FIRST_LAYER.md) | First-layer boundaries (tight, slack one to three), restriction certificates and counters, residual completion. |
| [L18065 sweep triage](sat-search/results/l18065/README.md) | [Rank and terminal decomposition](sat-search/results/l18065/RANK_PREFLIGHT.md) establish the plain and owned AO2 minima of all 21 sweep graphs with checked witnesses. [Non-graph transfer](sat-search/results/l18065/COMPLETE_TRANSFER.md) completed six controls under the same cap that limited four full-synthesis runs. The [region-order symmetry screen](sat-search/results/l18065/REGION_ORDER_SYMMETRY.md) found no reliable comparator speedup; budget 14 stays open. |
| [NOTES_NATIVE](sat-search/NOTES_NATIVE.md), [NOTES_BASELINES](sat-search/NOTES_BASELINES.md) | Native C++ kernels; external AIG baselines. |
| [NOTES_SYNTHESIS_BENCH](sat-search/NOTES_SYNTHESIS_BENCH.md), [NOTES_SYNTHESIS_FOLLOWUP](sat-search/NOTES_SYNTHESIS_FOLLOWUP.md) | Frozen corpus, endpoint verification, sharing hardness, regional certificates. |
| [NOTES_PORT_CERTIFICATES](sat-search/NOTES_PORT_CERTIFICATES.md) | Port ranks, provider eligibility, global capacity. |
| [NOTES_COMPLETE_FRONTIER](sat-search/NOTES_COMPLETE_FRONTIER.md) | Complete-function FPT, counted NOTs, rank-tight certificates. |
| [NOTES_COFACTOR_WITNESS](sat-search/NOTES_COFACTOR_WITNESS.md), [NOTES_ORIENTATION_QUOTIENT](sat-search/NOTES_ORIENTATION_QUOTIENT.md), [NOTES_SAT_ENCODING_BOUNDS](sat-search/NOTES_SAT_ENCODING_BOUNDS.md) | Cofactor upper bounds, target-directed orientations, SAT-encoding bound review. |
| [NOTES_L1343](sat-search/NOTES_L1343.md) | Fixed-prefix and cube-search work with exact shard scope. |
| [NOTES_PEQUALNP_PROOFS](sat-search/NOTES_PEQUALNP_PROOFS.md) | Comparison with the pequalnp-proofs counted-NOT model. |
| [NOTES_ESSENTIAL_SUPPORT_BOUND](sat-search/NOTES_ESSENTIAL_SUPPORT_BOUND.md) | Local Lean proof of the essential-input support bound, scope, baseline and next generalizations. |
| [Verification audit](sat-search/verify/AUDIT.md) | Reference solver, differential harnesses, evidence manifests, historical gaps. |
| [Techniques and reproduction](sat-search/RESEARCH_TECHNIQUES.md) | Search techniques, how to read the benchmarks, reproduction commands. |
| [Research direction](sat-search/workflow/DIRECTION.md) | Priorities, effort split, closed directions. |

See the [shard proofs and research notes](sat-search/NOTES_L1343.md), [cross-family benchmark report](sat-search/NOTES_SYNTHESIS_BENCH.md), [audit and endpoint follow-up](sat-search/NOTES_SYNTHESIS_FOLLOWUP.md), and [legacy graph results](README.md#results-so-far).
