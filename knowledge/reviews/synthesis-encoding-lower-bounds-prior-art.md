# Prior art: semantic lower bounds versus SAT and synthesis encodings

**Review date:** 2026-12-01
**Scope:** explicit circuit lower bounds stated through SAT/CNF input encodings; exact-synthesis SAT encodings; proof-size lower bounds; and whether any theorem transfers among them. Full-text status and publication status are stated source by source. This is a bounded review, not a complete survey of proof complexity or encoding theory.

## Executive distinction

Three different objects may be called a “SAT encoding” in this research:

1. **A Boolean function whose input is an encoded SAT instance.** For example, PEqualNP’s language `SAT` maps a bit string to 1 iff it is a valid encoding of some satisfiable CNF. A lower bound on circuits computing this function is a semantic circuit lower bound for that exact language and encoding.
2. **A CNF formula encoding a bounded circuit-synthesis question.** Inputs/auxiliary variables describe a candidate circuit, and clauses enforce its size, topology, and agreement with a truth table or specification. An UNSAT certificate can establish that this particular CNF is unsatisfiable. It implies no target circuit exists only when the CNF represents every permitted circuit in the pinned model and every satisfying assignment corresponds to a valid one.
3. **A proof of UNSAT in a proof system.** Resolution, DRAT/RAT, LRAT, or another system has its own proof-size measure. A checked refutation proves UNSAT of the exact CNF; a lower bound on refutation size is about the CNF and proof system. It is not a circuit-size lower bound by itself.

The bridge in (2) is a semantic equivalence theorem: (i) every satisfying CNF assignment extracts a legal circuit of size at most s, and (ii) every legal circuit of size at most s induces a satisfying assignment. With that bridge, a checked refutation proves the finite semantic claim “no circuit in this model of size ≤s computes the specified target.” Without the second direction, omitted topologies or unsound symmetry breaking can leave valid small circuits out. Without a checked refutation, solver UNSAT output is only a solver verdict. Proof length and solver runtime remain separate from circuit size even when both are measured on the same encoded instance.

## Local PEqualNP results: exact target and boundary

The local encoding note defines PEqualNP’s target language as `SAT = {x | ∃φ, encodeCNF φ = x ∧ Satisfiable φ}`. It gives a precise bit grammar for literals and clauses and pins two separate circuit costs: free-NOT binary AND cost and counted AND/OR/NOT cost (`sat-search/NOTES_SAT_ENCODING_BOUNDS.md:1-22`).

The same note records the external theorem L-clb-041: at input length 4k+2, k≥4, every fan-in-two AND/OR/NOT circuit deciding this exact `SAT` predicate has at least 5k+1 gates. Its proof uses repeated two-gate input restriction and an essential-input support bound (`sat-search/NOTES_PEQUALNP_PROOFS.md:59-71,169-184`). This is a **semantic circuit-size result about the SAT language as a Boolean function**. The local note is explicit that it “is not a SAT-solver encoding” and “has no connection to our CNF synthesis encodings” (`NOTES_PEQUALNP_PROOFS.md:177-178`). That distinction is mathematically correct: the circuit being lower-bounded computes membership of encoded formula strings, while a synthesis CNF asks whether a smaller circuit for a separately supplied finite target exists.

The later local `SatBridge` result (`sat-search/lean/SatBridge/SixBit.lean:107`; `SixQ.lean:176-208`) fixes marker-string positions so membership in this same PEqualNP `SAT` language becomes conjunction of q pair-equalities. It proves the 6Q-slice counted-basis bound 8Q−3 for Q≥2. The exact string identity, target language, length restriction and model transfer are essential hypotheses. It is not a lower bound on resolution proofs of the synthesis CNF, nor on “SAT” under another serialization. Repository notes say the end-to-end 6Q theorem and bridge were built and axiom-audited, but this review did not rebuild them (`NOTES_SAT_ENCODING_BOUNDS.md:128-135,160-178`). The stronger robust identifier and all-even results are not all uniformly formalized; retain their statuses from the local note.

**Correctness evidence:** local proof and external Lean theorem status are as reported by repository records; no build/test was run in this audit. The exact bit grammar and local theorem declarations are identified above.
**Publication status:** internal repository/proof-desk material; no peer-reviewed publication of these exact bounds was established here.
**Novelty:** the marker-string identity and its application are encoding-specific results; their relation to other serializations requires an explicit reduction. No novelty conclusion follows from this bounded search.

## Primary prior art

### Circuit lower bounds for an encoded 3-SAT decision function

Theodoros Yianni and Sahibzada Allahyar, “A (17/7−o(1))n Circuit Lower Bound for Binary-Encoded 3-SAT,” arXiv:2611.30887v1, submitted 2026-11-23. **Full text reviewed** for Definitions 2.1–2.3, Theorems 1.1, 8.1 and 8.2, and the proof sections §§3–8. ArXiv lists no conference or journal venue. The text cites a Zenodo v5 proof package dated 2026-11-03, DOI 10.5281/zenodo.23925452; its relation/version ordering to arXiv v1 is unresolved here, so the source records retain both identifiers separately.

The paper defines a total Boolean function on exactly n=3m(w+1) input bits, where m=2^w−1 clauses over m available variables, w≥5. Each literal carries a w-bit variable identifier and sign. Identifier zero is rejected; unused variables, repeated literals, repeated clauses and tautologies are permitted. For this function Fw, along those specified lengths, Theorem 1.1 proves C_B₂(Fw) ≥ (17/7)n−O(n log log n/log n), with an alternate weighted-modular restriction giving loss O(n/√log n). Here B₂ is the full set of binary Boolean gates, gate count counts internal gates, depth and sharing are unrestricted. Theorem 8.2 is the detailed encoding-specific statement. The proof embeds robust full-degree Boolean tests in variable identifiers, combines weighted gate elimination and a nonlinear-gate lower bound, and accounts for the bits fixed by restrictions.

This is a direct prior-art analogue in *kind* to PEqualNP’s SAT-string lower bounds: both choose a complete bit-string encoding of a satisfiability language and lower-bound circuits computing its membership function. It is not presently a theorem about the PEqualNP encoding. Their field grammar and local `encodeCNF` grammar differ; no length-preserving reduction with controlled circuit overhead was verified. Therefore neither coefficient subsumes the other for a common target without that reduction. Likewise this theorem says nothing directly about how long a CDCL solver takes to refute a CNF generated by exact synthesis.

**Correctness evidence:** full proof text was reviewed; the paper reports Lean proofs and axiom auditing, not independently built in this review.
**Publication status:** arXiv preprint v1; venue not stated in the record.
**Novelty:** strong recent prior art for its exact serialization and model. Comparison with PEqualNP is open pending a formal encoding reduction.

### CNF encoding complexity is a different measure

Andrew Krapivin, Benjamin Przybocki and Bernardo Subercaseaux, “The CNF Encoding Complexity of Boolean Functions,” arXiv:2611.05614v1, submitted 2026-11-03. **Full text reviewed** for Definition 1, Theorems 2, 4 and 5, and the encoding construction and counting sections. No publication venue is listed in the reviewed arXiv record.

Their definition measures the minimum number of clauses in a CNF encoding (φ,X,Y) of a Boolean function f, where auxiliary variables Y are existentially quantified: f(x)=1 iff there exists y satisfying φ(x,y). This is a nondeterministic, nonuniform representation measure, not the minimum number of gates in a deterministic circuit computing f and not the size of a resolution proof. Theorem 2 says that if f is evaluated by an accepting nondeterministic RAM in time t with m advice bits and at most b advice bits accessed per input, then enc(f)=Õ(t+√(mb)) clauses, constructibly in polynomial time given the advice. Theorem 4 gives enc(f)=n^k/2^{Ω_k(√log n)} for every k-CNF Boolean function, while Theorem 5 gives a deterministic polynomial-time encoding of size O_k(n^k(log log n)^3/log²n). Theorem 5 is an upper bound on encoding clauses; their counting lower bounds concern bounded-width CNF encodings and clause counts.

The result is relevant when optimizing SynSat’s CNF representation: fewer clauses can change solver behavior and certificate size. It does **not** produce a lower bound on the size of circuits computing f, nor a lower bound on proof length for an arbitrary exact-synthesis CNF. Existential auxiliaries, clause width, total literals, and proof-system complexity are distinct parameters. Its classical antecedent is the circuit-to-CNF/Tseitin direction: a circuit can be represented by a linear-size local CNF encoding with auxiliary gate variables. The converse does not follow from a small clause count; the preprint explicitly studies why CNF encoding size can differ substantially from nondeterministic circuit complexity.

**Correctness evidence:** precise source definitions and theorem statements reviewed in full text; no independent proof checking.
**Publication status:** arXiv preprint v1.
**Novelty:** source’s stated clause upper bounds are prior art for CNF representation/encoding optimization, not semantic circuit-size lower bounds. Applicability is to SAT encoding engineering, not a direct theorem bridge.

### Exact-synthesis encodings and optimality conventions

Winston Haaswijk, Mathias Soeken, Alan Mishchenko and Giovanni De Micheli, “SAT-Based Exact Synthesis: Encodings, Topology Families, and Parallelism,” *IEEE Transactions on Computer-Aided Design of Integrated Circuits and Systems* 39(4), 871–884 (April 2020), DOI 10.1109/TCAD.2019.2897703. The article was received 2018-08-27, revised 2018-11-20, accepted 2019-01-10, and first published online 2019-02-04. **Full text reviewed** for model/optimality (pp. 871–873), CNF encodings and symmetry experiments (pp. 874–877), topology families (pp. 878–882), and parallelism results (pp. 882–883).

Their exact synthesis question is existential: whether a Boolean chain with exactly r steps implements the target. The optimum is explicitly relative to the Boolean-chain model; the paper warns another circuit convention, including cyclic combinational circuits, may use fewer primitives. It compares three encodings and optional symmetry breaks and reports benchmark-dependent runtime differences; those are experiments, not a theorem that one encoding or symmetry set is generally superior. Its topology-family partitioning constrains search and enables parallel work; for a lower-bound conclusion, every topology omitted from the CNF family still needs coverage by a completeness argument.

**Correctness evidence:** full model and methods reviewed; empirical claims are only those measured in the paper.
**Publication status:** peer-reviewed journal article, IEEE TCAD 39(4), 2020.
**Novelty:** methodological and empirical precedent for exact synthesis encodings, symmetry, and topology partitioning. It establishes no generic SAT-proof-size/circuit-size implication beyond exactness in its defined chain model.

### Structured reductions to MCSP: a genuine but assumption-sensitive bridge

Valentine Kabanets and Jin-Yi Cai, “Circuit Minimization Problem,” *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC 2000)*, pp. 73–79, DOI 10.1145/335305.335314. The author manuscript is dated 1999-11-15. **Full text reviewed** for the MCSP definition and natural-reduction results, especially §3.1, Theorem 15 and §4 (author manuscript pp. 1, 7–9).

This paper illustrates that a reduction can provide a formal bridge from SAT hardness to semantic circuit lower bounds, but only under a strong structure condition. A “natural” Karp reduction maps instances of the same input length to MCSP truth tables whose length/variable parameter and size threshold depend on input length alone and are polynomially related. Theorem 15 states that if MCSP is NP-hard from SAT under such a natural reduction, then E has a family of functions outside P/poly infinitely often; additionally, E has functions of circuit complexity 2^{Ω(n)} infinitely often unless NP⊆SUBEXP. The implication is conditional on the hypothesized reduction, not a claim that any SAT encoding or SAT proof establishes hard circuits. The paper’s MCSP input is a truth table and size parameter, not an exact-synthesis UNSAT trace.

**Correctness evidence:** exact theorem and reduction definition reviewed in full source.
**Publication status:** peer-reviewed STOC 2000 proceedings; author manuscript supplies the reviewed full text.
**Novelty:** established conditional connection between structured SAT→MCSP reductions and explicit hard functions. Useful boundary: any proposed “SAT lower-bound bridge” should state the reduction, output truth-table length, and encoded threshold explicitly.

## Proof complexity connection: no automatic semantic bridge

The repository’s [CDCL proof-complexity review](../papers/cdcl-proof-complexity.md) already covers the relevant theorem boundary (especially §§1, 4 and 5; source lines 5-11, 31-41 and 43-60 at this review). Ben-Sasson–Wigderson’s size-width tradeoff transfers resolution width lower bounds to resolution proof-size lower bounds for a fixed CNF; CDCL simulations apply only to the formal learning/restart variants and overhead stated there. A DRAT/LRAT checker validates a refutation of exact clauses. None of those results asserts that a circuit synthesis encoding is complete for all circuits unless a separate encoder theorem supplies that fact.

For a finite synthesis target, the warranted inference is:

> complete and sound encoding of all circuits of size ≤s in the pinned model + checked UNSAT certificate for that exact CNF ⇒ no such circuit exists.

The proof length can be reported as a separate resource. A proof-size lower bound implies a solver runtime lower bound only for solvers whose refutations are guaranteed to be in the proof system being lower-bounded, with the corresponding simulation overhead. It does not prove an unrestricted circuit lower bound. Conversely, a semantic circuit lower bound for a language (including PEqualNP’s encoded SAT) does not show that a particular synthesis CNF has hard resolution refutations.

## Comparison ledger for SynSat and PEqualNP

| Object | Mathematical statement actually supported | Required bridge before claiming circuit lower bound |
|---|---|---|
| UNSAT solver answer on synthesis CNF | This solver run reports no model for those clauses | Independently check proof; establish exact clause provenance |
| Checked DRUP/LRAT/DRAT refutation | Exact CNF is unsatisfiable under the checker’s proof rules | Prove both directions of CNF↔candidate-circuit correspondence and pin model/topologies |
| Lower bound on resolution proof length | This CNF needs long resolution proofs | A semantic circuit bound does not follow; only solver runtime may transfer to systems simulated by resolution |
| PEqualNP `SAT` circuit theorem | Every circuit computing membership for the specified encoded-SAT function meets the gate bound on stated lengths | No synthesis CNF bridge needed; exact encoding and circuit model are part of theorem |
| Exact circuit-size CNF encoding | No circuit of size ≤s exists if encoding is complete/sound and its UNSAT proof checks | Keep completeness despite symmetry breaking, topology restrictions, propagation or preprocessing |
| Minimum CNF encoding complexity | Fewest clauses in an existential-auxiliary CNF representation of f | Does not equal deterministic gate complexity or refutation size |
| Yianni–Allahyar binary 3-SAT result | Semantic circuit lower bound for their total function and specified bit format | To compare with PEqualNP, prove a function reduction with input-length and gate-cost control |

## Actionable review points

- For each SynSat exclusion, save a statement of the target truth table/partial promise, basis, cost, constants, gate ordering, and the exact completeness argument for the generated CNF. Then store a checked proof against the CNF hash.
- For symmetry constraints, prove that every target-realizing circuit can be transformed to an equivalent representative satisfying the symmetry clauses without exceeding the gate budget. If the rule only covers one topology or assumes a normal form, label the result as restricted.
- For local PEqualNP results, preserve exact `encodeCNF` grammar, full-string semantics, and the counted-NOT/free-NOT transfer. The string restriction `11x10y` plus `110100` is a semantic restriction on the language function; it is not itself a synthesis-CNF variable assignment or a proof-complexity result.
- If mapping Yianni–Allahyar to PEqualNP, write an explicit reduction on bit strings and prove output length and circuit simulation costs in both directions. Until then, report adjacent prior art without claiming subsumption.
- Keep three separate data fields in any research record: semantic gate lower bound; encoding soundness/completeness; proof-system result and proof size. Do not promote timeouts, large proof files, or UNSAT verdicts into a different field.

## Open items

- A full source-level audit of the exact local SAT synthesis encoders and symmetry constraints was outside this bounded batch; inspect their implementation and prove model completeness separately.
- No equivalence/reduction between the PEqualNP SAT serialization and Yianni–Allahyar’s binary 3-SAT serialization was established.
- Current publication status for arXiv:2611.05614 and arXiv:2611.30887 remains preprint-only in the records reviewed; monitor venue versions later.
- The exact theorem correspondence between every local generated CNF and the machine-checked packet pipeline remains a repository engineering obligation, not a literature fact.

## Sources reviewed

Machine-readable source records are in [synthesis-encoding-lower-bounds-prior-art.sources.jsonl](synthesis-encoding-lower-bounds-prior-art.sources.jsonl). The separate [CDCL proof-complexity review](../papers/cdcl-proof-complexity.md) contains the exact resolution/CDCL sources and theorem references; this note does not duplicate that bibliography.
