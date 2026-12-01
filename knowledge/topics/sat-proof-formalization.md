# SAT synthesis, proof certificates, formalization and PEqualNP

*Coordinator topic review · started 2026-12-01*

## Scope and repository target

The repository studies exact finite-function synthesis and analytical lower bounds in several
distinct models: monotone AND/OR circuits; free-NOT binary-gate cost; counted AND/OR/NOT cost;
multi-output chains; SAT encodings for complete and partial truth tables; and PEqualNP's specific
encoded-CNF circuit model. These models are not interchangeable. In particular, a SAT solver's
UNSAT answer is an algorithmic verdict; a checked DRAT/DRUP trace certifies the exact CNF; neither
alone proves that the encoding faithfully represents the intended unrestricted circuit problem.
That final bridge is a separate proof obligation.

## Exact synthesis encodings

### Haaswijk–Soeken–Mishchenko–De Micheli (2020)

**Source:** Winston Haaswijk, Mathias Soeken, Alan Mishchenko, Giovanni De Micheli, “SAT-Based Exact
Synthesis: Encodings, Topology Families, and Parallelism,” *IEEE Transactions on Computer-Aided
Design of Integrated Circuits and Systems* 39(4), 871–884 (April 2020), DOI
[10.1109/TCAD.2019.2897703](https://doi.org/10.1109/TCAD.2019.2897703); reviewed author manuscript:
[EPFL PDF](https://si2.epfl.ch/demichel/publications/archive/2020/winston-exact.pdf).
Received 2018-08-27, revised 2018-11-20, accepted 2019-01-10, first published 2019-02-04;
volume issue dated April 2020. **Full text reviewed**: model and optimality caveat (pp. 871–873),
encoding and symmetry experiments (pp. 875–877), topology families and parallelism (pp. 879–883).

**Model:** a Boolean chain is a topologically ordered DAG of k-input Boolean operators, with common
input support and possibly multiple outputs; its size is the number of operator steps. Optimum is
relative to that model (pp. 871–873). This matters: chain exactness does not establish optimality
under a different circuit convention.

**Methods/results:** compares SSV, MSV and DITT SAT encodings and multiple optional symmetry breaks.
On all 222 four-input NPN classes with two-input operators, best/worst symmetry configurations
differed by as much as 14.5x (SSV), >9x (MSV), and 5.5x (DITT); across tested families the largest
reported encoding gap was 3.5x and symmetry gap 72x. More symmetry constraints did not monotonically
improve runtime (paper pp. 875–877). Boolean fences / partial DAG topology families constrain the
structure search; experiments report up to 2x runtime reduction, up to 51x more solved instances,
and topology-based parallelism up to 7x versus generic parallel SAT and 68x versus sequential on
their workloads (pp. 879–883). These are empirical outcomes on their benchmarks, not universal
complexity guarantees.

**Comparison/action:** supports the repository's practice of matching encodings, symmetry settings,
and runtime evidence separately. It motivates topology-conditioned SynSat partitions and sharing
classes, but its Boolean-chain topology generation is not automatically a sound pruning rule for
the repo's exact target/model. Any omitted topology class requires a completeness proof or the
search must remain a witness-finding subroutine. It is complementary to the repository's analytical
support, port and excess bounds.

### Exact encoding adequacy and normal-form scope (Reichl, 2024 dissertation)

Reichl’s full-text thesis (Part II §§8.1.3, 9.1–9.3; printed pp. 67, 75–83) gives a topologically ordered labeled-DAG SAT encoding and an alternate QBF encoding. Lemma 9.1 and Corollary 9.1 (p. 76) show size-preserving polarity normalization **for normal targets** (f(0^n)=0^m) in its fixed-fanin arbitrary-operation gate-count model. This does not automatically preserve size for arbitrary target output polarity, charged NOT gates, free signed wires, or other constants/output conventions.

The encoding trust boundary is separate from proof-checker correctness:

- For a faithful exact-synthesis CNF, prove both directions: every legal candidate circuit has an assignment, and every satisfying assignment decodes to a legal circuit computing the target. If symmetries or cardinality auxiliaries are used, their completeness and interpretation need corresponding lemmas.
- For a fixed-circuit counterexample miter, the UNSAT-to-equivalence direction only needs every real counterexample to induce a satisfying miter assignment. A checked UNSAT proof then excludes all counterexamples. The reverse decoding direction helps establish a faithful miter but is not needed for that implication alone.
- DRAT/LRAT/GRAT/VeriPB checking certifies the exact parsed formula; it does not prove the generator emitted the intended synthesis relation. QBF encodings require an appropriate QBF proof/certificate path.

See the [Luna exact-adequacy review](../reviews/sat-certificates-exact-synthesis-luna-third-pass.md) for source history, full statements, SAT/QBF quantifier structure, page references, and transfer limits. The thesis recaps an encoding due to earlier work; it is not treated here as introducing that SAT encoding.

## Proof-producing SAT and checked exclusions

### Additional verified-checker source pass

The [Luna SAT/Lean follow-up](../reviews/sat-proof-formalization-luna-followup.md) adds three
transferable trust-boundary examples. LeanSAT's bit-blast/AIG/CNF/LRAT chain now lives in
`Std.Tactic.BVDecide`; Mathlib's `lrat_proof` imports an exact CNF and LRAT trace, while
`debug.skipKernelTC` explicitly bypasses proof checking and must be absent from evidence runs.
Codel–Avigad–Heule's Lean LSR checker has a stateful line-soundness theorem under its
`models R F C` representation invariant; that does not establish SynSat's symmetry-breaking
soundness. Lammich's Isabelle `lrat_isa` gives an independent LRUP/LLVM checker with an explicit
DIMACS grammar. For each use, separately record encoding adequacy, certificate validity, checker
revision/toolchain, and the final semantic conclusion.

### LRAT: Cruz-Filipe et al. (CADE 2017)

**Source:** Luís Cruz-Filipe, Marijn Heule, Warren Hunt Jr., Matt Kaufmann, Peter Schneider-Kamp,
“Efficient Certified RAT Verification,” *Automated Deduction—CADE 26*, LNCS 10395, 220–236 (2017),
DOI [10.1007/978-3-319-63046-5_14](https://doi.org/10.1007/978-3-319-63046-5_14), [arXiv:1612.02353](https://arxiv.org/abs/1612.02353).
Conference paper; submitted manuscript reviewed. **Full text reviewed**, especially LRAT checker
soundness and formalization (PDF pp. 5–9; extracted Theorem 1 near page 8).

**Theorem 1 (soundness, stated):** if `check_LRAT` returns YES on formula \(\varphi\) and resulting
formula \(\varphi'\), then the proof is valid and satisfiability of \(\varphi\) implies
satisfiability of \(\varphi'\). The refutation checker has a formally verified correctness theorem
in ACL2; Coq/ACL2 checkers use LRAT hints to reduce validation to simple propagation steps. The
format strengthens GRIT/DRUP-style proof traces to support RAT additions used by modern solvers.
The paper reports proof-checking very large certificates and identifies checker performance and
input parsing/formula correspondence as separate trust-boundary issues (pp. 8–10).

**Comparison/action:** aligns with the repository's independently checked DRUP exclusions.
Persist the exact CNF bytes, trace bytes and hashes; verify the trace with an independent checker.
Then separately audit the SAT encoding against the pinned circuit semantics. A certificate for an
unsound or over-restricted CNF does not establish the desired lower bound. Lean is a natural place
to formalize a small trusted CNF checker or a semantic bridge for reusable encodings; the PEqualNP
official flow already supplies the analogous exact-file proof gate.

### GRAT: Lammich (2017; extended journal article 2020)

**Source:** Peter Lammich, “Efficient Verified (UN)SAT Certificate Checking,” *Journal of Automated
Reasoning* 64, 513–532 (issue 2020; published online 2019-06-04), DOI
[10.1007/s10817-019-09525-z](https://doi.org/10.1007/s10817-019-09525-z). It extends his CADE 2017
paper (LNCS 10395, 237–254, DOI
[10.1007/978-3-319-63046-5_15](https://doi.org/10.1007/978-3-319-63046-5_15)). **Full text
sections 1, 2 and 8 reviewed** via the publisher PDF/manuscript text.

The paper presents GRAT: a two-phase toolchain where an untrusted phase enriches DRAT with hints,
then a verified checker validates the enriched proof against the original CNF. Its formalization
covers checker implementation down to the integer-array formula representation. It reports
benchmarks against DRAT-trim and LRAT. The reported average 2.2x speedup with eight threads applies
to instances whose single-thread GRAT generation exceeded 100 seconds; parallelism accelerates the
generator's backward-checking phase, not the verified checker. The authors describe an earlier
DRAT-checker bug and parser overflow issues,
illustrating why proof-checking implementation and formula parsing are within the trusted boundary.

**Comparison/action:** favor proof formats/checkers that preserve transparent CNF provenance and
can independently validate the final artifact. The repository already follows this pattern for
selected proof packets. For generated multi-megabyte proofs, verified checker speed, exact input
parsing, and archived hashes are relevant infrastructure; solver runtime alone is not enough.

### DRAT-trim, FRAT and pseudo-Boolean proofs

The [proof-system audit](../reviews/proof-producing-sat-certificate-systems.md) distinguishes
executable RUP/DRAT checking, FRAT as a solver-to-elaborator format that is converted to LRAT, and
pseudo-Boolean proof paths. DRAT permits RAT additions beyond RUP, but published fuzzing/Coq review
found implementation incompleteness for some valid deletion-bearing traces; rejection alone does
not prove invalidity. FRAT improves proof logging/elaboration engineering, not semantic assurance
unless its output is checked by a trusted LRAT path. VeriPB is a PB proof language; its documented
CakePB backend is formally verified for the exact PB/CNF instance, while PBLean offers composable
Lean theorems for its supported proof rules. In every case, a separate complete and sound synthesis
encoding theorem is needed before an UNSAT certificate excludes all circuits in the intended model.

## SAT, CDCL and proof complexity

CDCL's learned-clause reasoning is connected to resolution proof systems, which gives a principled
interpretation of UNSAT proof length and a source of lower bounds on solver traces. Ben-Sasson and
Wigderson's size-width tradeoff (STOC 1999; journal version 2001) is a standard tool: short
resolution refutations imply bounded width, and width lower bounds imply size lower bounds. See
[“Short Proofs Are Narrow—Resolution Made Simple”](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf),
Theorems 3.3–3.4 and the ensuing size-width bound. Paul Beame, Henry Kautz and Ashish Sabharwal's
“Towards Understanding and Harnessing the Potential of Clause Learning,” *Journal of Artificial
Intelligence Research* 22 (2004), 319–351, DOI [10.1613/jair.1410](https://doi.org/10.1613/jair.1410),
appeared in earlier IJCAI/SAT 2003 forms; arXiv:1107.0044 is a later posting, not the publication
date. The reviewed result analyzes FirstNewCut and natural refinements of resolution, and shows
CL− with unlimited restarts can be as powerful as resolution; this is not a blanket result for
practical CDCL solvers. These results concern proof complexity, not the semantic circuit-size lower
bound directly.

**Research implication:** SAT search plus DRUP/LRAT (and other proof formats when a checker is
actually wired into the local pipeline) can yield machine-checkable evidence
that a particular encoded budget is impossible. The theorem being claimed still depends on
encoding completeness and exact correspondence with the target circuit model. Solver settings,
search order and learned clauses affect performance and proof size; they do not change soundness
when all clauses and proof steps are checked.

## Lean formalization of lower bounds

### Lean circuit-complexity formalizations

The focused source-level audit in [Lean formalizations of circuit complexity and certified SAT](../papers/lean-formalization.md) reviews Wesonga's arXiv:2609.24188 paper sections and pinned Lean source, the Empirical Circuit Complexity project, and LRAT-Catcher. Wesonga's formal theorem is a fixed-depth, unbounded-fan-in PARITY lower bound; the formal statement's depth is `d+1` because the output wire contributes to the project depth convention. A full-tree source search found no `sorry`, `admit`, or top-level `axiom`, but the build was not independently run. The empirical project is closer to local free-NOT fan-in-two minimization, but five `sorry` occurrences were found in its size-three proof file and their theorem dependencies remain unmapped. LRAT-Catcher proves unsatisfiability of the exact parsed or Lean-defined CNF; the synthesis encoding bridge remains separate.

**Comparison/action:** these are reusable formalization precedents, not duplicates of the repository's finite exact-size AND/OR/NOT proofs or PEqualNP bridge. Preserve depth, basis, constants, wire, and proof-axiom conventions before reusing definitions or transferring any theorem.

## Existing PEqualNP mathematics in this repository

The [upstream source-provenance audit](../reviews/pequalnp-upstream-provenance-audit.md) resolves the
checked-out external repository to commit
`d9f1ea2300fb989bcc5a183cc7a06e2dfaad0859`; it records that the Lake path dependency does not enforce
the Git revision, so reproduce that exact source snapshot before relying on a fresh build. The audit
also separates upstream `L-clb-041` and `L037` from similarly named MCSP declarations, and gives the
precise prefix-pivotality assumptions of `fix_many`.

The internal mathematical source remains [NOTES_PEQUALNP_PROOFS.md](../../sat-search/NOTES_PEQUALNP_PROOFS.md)
and [NOTES_SAT_ENCODING_BOUNDS.md](../../sat-search/NOTES_SAT_ENCODING_BOUNDS.md). Its results
include exact gate-elimination lemmas, a binary-gate model transfer, coordinate-restriction excess
monotonicity, XNOR conjunction bounds, and SAT-encoding-specific restrictions and lower bounds.
Some are formally checked in the local Lean model and some in an external PEqualNP Lean model;
the models and counted/free NOT costs must be kept explicit. Do not infer a general SAT circuit
lower bound from a lower bound on a particular encoding's accepted strings without the proved
reduction and model-transfer lemma.

The [local 6Q source audit](../reviews/pequalnp-local-sat-string-proof-audit.md) traces the
`word_mem_sat` identity, exact external-to-local gate translation, L037 support premise, and
`8Q−3` arithmetic. It records the build/axiom state from repository notes only, not a fresh build.
Separately, Wegener's 1987 Theorem 3.2, p. 126, establishes the exact `4q−1` equality-test bound in
the `U₂` basis. The arbitrary disjoint-pair/unused-input local generalization still needs an explicit
size-preserving model correspondence; the external theorem does not prove that extension by itself.

The literature search for “PEqualNP” did not identify a standard external paper under that exact
name. Treat the project as a repository-specific mathematical program unless a citation chain from
the upstream project establishes otherwise. Relevant external links for gate elimination and
explicit lower bounds are tracked in [foundations.md](../papers/foundations.md).

| Local result | Exact role and proof boundary | Reuse opportunity |
|---|---|---|
| `gate_elim_two`, `fix_many`, `dep_lower_set` in upstream `PEqualNP` | Counted AND/OR/NOT circuit lower bounds; source statements and selected proofs read at resolved commit `d9f1ea2300fb989bcc5a183cc7a06e2dfaad0859`; no build or desk-response replay | Port reusable support/restriction lemmas only after compiling the exact revision and checking axioms; preserve `fix_many`'s quantified prefix-pivotality conditions |
| `bypass`, `delete_dead`, `bypass_many`, `restrict_eliminates` in `sat-search/lean/CircuitLemmas/GateElim.lean` | Free-NOT binary AND model; gate deletion/restriction formalized locally, axioms audited to standard list | Generalize transformation API while keeping its model distinct from counted-NOT |
| `xnorConj_lower` and `excess_restriction` | Local checked theorem is `4q−1` for pairwise-disjoint XNORs; Wegener Thm. 3.2 proves exact equality-test complexity in `U₂` for fixed coordinate pairs. The arbitrary-pair/unused-input model match is not formalized by this audit. Restriction theorem applies to coordinate fixes, **not** input identifications. | Candidate library for special target reductions; cite Wegener for the fixed-pair mathematical bound and keep local model extension separate |
| `transfer`, `word_mem_sat`, `sat_six_lower'` in `SatBridge` | Bridges the external counted circuit model to free-NOT cost; proves SAT lower bound (8Q-3) at input length (n=6Q), (Q\ge2) | Template for end-to-end theorem: exact language identity, model transfer, target lower bound, finite length arithmetic |
| Official PEqualNP packaged proof checker | Checks exact submitted Lean source under the upstream imports, axioms and statement | For every SAT-derived exclusion, archive CNF/trace/hash separately; never substitute a solver verdict for the official theorem proof |

The catalog in [NOTES_PEQUALNP_PROOFS.md](../../sat-search/NOTES_PEQUALNP_PROOFS.md) contains
additional graph-family facts (paths, cycles, forests), first-reader/funnel lemmas (including
L-meta-107), support bounds, and worked refutations of false conjectures. Its evidence grades are
not uniform: upstream proof terms were not locally rebuilt in that review, and model transfer and
paper-level audits remain explicit obligations.

## Open obligations

### Checker correctness is separate from synthesis correctness

The proof-format pass in [`proof-sat-verification-literature-batch.md`](../reviews/proof-sat-verification-literature-batch.md) sharpens the local certificate boundary. FRAT is solver-to-elaborator infrastructure; the elaborated LRAT proof must still check against the exact CNF. For DRAT, the reviewed FMCAD source distinguishes operational and specified trace semantics, whose accepted trace sets are incomparable, while proving that an operational-checker-accepted refutation still entails UNSAT. Archive the exact CNF and hash, checker implementation/version and semantics, then establish independently that every legal circuit in the claimed class maps to a satisfying assignment of the exclusion CNF. For a synthesis witness, also check model extraction and simulate it; for an optimum, include a size-k witness and exclusions at every lower size. Neither FRAT nor DRAT proves the encoding bridge or completeness of pruning/topology restrictions.

- Run independent builds of the Wesonga and LRAT-Catcher projects if toolchain/runtime permits;
  inspect LRAT theorem axiom closures and map Empirical's five holes to dependent claims.
- Add the exact repository source records for SAT encoding lower bounds and PEqualNP lemmas, keyed
  to upstream commit and Lean declarations; connect each bound to its corresponding CNF semantics.
- Review recent CDCL restart/learning simulations and current proof formats beyond LRAT/GRAT where
  they apply to the repository's artifact pipeline.
