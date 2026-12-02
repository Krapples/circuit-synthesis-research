# Lean formalization of Boolean circuit complexity: second pass

**Review date:** 2026-12-01. **Scope:** additional primary-source pass focused on reusable formal models and a formalized exact circuit lower bound. I read the mathematical sections of Morse's full arXiv paper (§§2–10), inspected the public repository README and current N4 declaration interface, and checked the reported replay page. I did not clone or build the Lean project, replay the artifact, or change local proof grades. The replay/build statements below are attributed to their sources.

## New result: exact unrestricted Boolean multiplicative complexity of Mul_4

Gregory Morse, “Unrestricted Boolean Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places, Hasse Jets, and the Failure of Nonlinear Feedback,” arXiv:2608.30238v1, submitted 2026-08-31, DOI [10.48550/arXiv.2608.30238](https://doi.org/10.48550/arXiv.2608.30238). The arXiv record and full paper were reviewed; no peer-reviewed venue or later version was established in this pass.

### Model and theorem

Definition 2.1 (full text, §2.1, HTML lines 90–106) defines Boolean functions in algebraic normal form over F₂, with idempotence xᵢ²=xᵢ. XOR, constants, and linear recombination are free. Each counted AND gate multiplies any two functions in the current F₂-linear span of affine inputs and previous gate outputs; its result joins that span. Thus the model allows nonlinear feedback and reuse of earlier products. Circuit size is the number of AND gates. The target Mul_n : F₂^(2n) → F₂^(2n−1) outputs the coefficient convolution of two n-bit polynomial coefficient vectors.

**Theorem 9.1 (§9, full text lines 894–921):** MC∧(Mul_4)=9 in this unrestricted XOR–AND model. The upper bound is an explicit nine-AND Karatsuba–Ofman circuit. For the lower bound the paper first excludes seven gates by a dimension obstruction. Assuming eight gates, it normalizes the circuit and tracks rational-place products and the remaining defect: three useful products and one unique non-useful gate are forced; the high part of a seed is cubic; gate five cannot use the seed; then gate five forces a first-order rational tangent/Hasse jet. Theorem 8.5 excludes gate six as useful both in the low-low and seed-using cases, contradicting the required eight-gate structure. The proof is a structural algebraic-geometric argument, not an exhaustive enumeration of all eight-gate topologies.

Propositions 2.3–2.4 (§2.2, lines 143–209) give the small frontier MC∧(Mul_0..Mul_3)=(0,1,3,6). The n=3 lower bound uses target-dimension saturation and a quadratic-circuit-code obstruction. These exact values are useful checks for any independent encoding of this model.

The paper says this answers a question of Boyar and Find for this natural vector-valued quadratic function: nonlinear feedback does not lower the optimum below nine. It does not establish a general equivalence between unrestricted and quadratic/bilinear circuit complexity. Section 10 leaves n=5 open. The paper reports the quadratic/bilinear optimum 13 and a finite-geometry value ρ₃(5)=7<9, but explicitly treats the latter as computational evidence rather than proof; Conjecture 10.2 remains conjectural. No n=5 exact theorem should be inferred.

### Formal representation and verification boundary

The paper's reproducibility section (§9, lines 922–936) says Boolean ANFs are represented canonically by finite sets of squarefree monomials, multiplication by union, and simultaneous evaluation establishes equivalence between canonical ANFs and Boolean functions. An r-AND circuit is a sequence of products whose factors lie in the span of affine inputs and preceding outputs. This is a close match to the mathematical unrestricted XOR–AND model, including idempotence and nonlinear feedback.

The paper identifies UnrestrictedBooleanMul.N4.mc_mul_four : MC (Mul 4) = 9 as the exported result. It reports a pinned n4-arxiv-v2 release on Lean 4.32.1 and says the build, axiom audit, and leanchecker pass; it reports only the standard axioms propext, Classical.choice, and Quot.sound, with no sorry/admit, project axiom, native_decide, or bv_decide. The repository's current README describes later main-branch tooling/toolchain (Lean 4.35.0-rc3), so current-main instructions must not be mistaken for the paper's pinned release. A third-party VibeMathed page reports replay of n4-arxiv-v2 (commit prefix 2ebc0cf4) with Lean 4.32.1, lake build, axiom audit, and leanchecker; I did not independently verify the page's artifact linkage or rerun it. Classification: **paper-proved and reported formally verified; third-party replay reported; not independently rebuilt in this review**.

This result is not a gate-count lower bound for the repository's free-NOT AND-only circuit model or general bounded-fan-in Boolean circuit size. It counts AND gates while granting free XOR and linear combinations over F₂; a valid transfer needs an explicit model reduction and cost comparison. The reusable technique is more general: when a hypothetical small circuit has only a few units of dimension/quotient defect, characterize the gates that can consume that defect and force an invariant (here rational-place tangent jets) that later gates cannot satisfy. This may inform certificate/rank and low-excess arguments, but is an analogy/opportunity, not an established reduction to local theorems.

## Comparison to existing formalized circuit work

| Work | Formal model/result | Correctness and verification status | Relation to exact synthesis |
|---|---|---|---|
| Morse, arXiv:2608.30238v1 | Unrestricted XOR–AND multiplicative complexity; exact MC(Mul_4)=9 | Full theorem/proof sections reviewed; paper reports pinned Lean proof and standard-axiom audit; third-party replay reported; no local reproduction | A genuine exact lower bound, but specialized vector-valued arithmetic function and a different cost basis |
| Wesonga, arXiv:2609.24188v1 | Fixed-depth unbounded-fan-in AND/OR/NOT AC⁰ circuits; PARITY size lower bound exp(Ω_d(n^(1/(d−1)))) | Paper and source provenance reviewed in existing local audits; no fresh build here | Asymptotic depth-restricted lower bound; not a finite fan-in-2 minimum result |
| Schlesinger et al., Empirical Circuit Complexity | Finite functions in fan-in-2 AND DAGs with free wire negations; exact-minimum project | Existing provenance audit reports five literal sorrys; exported theorem dependency closure remains open | Closest finite-minimum syntax, but claims depending on holes need dependency tracing; not yet a reusable complete theorem corpus |
| Kaufmann–Saccomani / LRAT-Catcher | Lean-checked circuit verification bridge or imported exact-CNF UNSAT, respectively | Existing replay review records reported checks and trust boundaries; neither is a circuit-minimization theorem | Reusable certificate plumbing only after the exact local circuit model, formula, and budget coverage are connected |

## Reusable formalization lessons for SynSat and PEqualNP

1. **State the semantic universe explicitly.** A formal circuit object should fix input and output arities, total or partial semantics, basis, fan-in, fan-out/reuse, constants, and which operations are uncounted. Morse's algebraic-function space makes its free XOR and AND cost explicit; that is precisely why its optimum cannot silently be compared to an AND-only benchmark.
2. **Make the circuit-to-function map canonical.** Squarefree ANFs plus the Boolean quotient give an extensional semantics for every gate sequence. For a SAT encoding, mirror this discipline: derive the exact candidate function from the encoded rows and prove the encoding's completeness/soundness direction needed for the claim.
3. **Separate witness and exclusion.** Exact minimum k requires a checked size-k construction and proof that every legal circuit of size <k is excluded. A theorem about one encoding or one topology partition is insufficient absent a coverage proof.
4. **Exploit defect budgets structurally.** The Mul₄ proof does not simply count all candidates; it classifies which gates can add a missing dimension and forces a local invariant. This suggests searching for a small set of gate roles in low-excess/rank arguments before SAT enumeration. Whether that transfers to certificate-intersection rank or distinction deficit is unresolved.
5. **Keep evidence axes separate.** A theorem statement in a paper, a checked source file, absence of textual holes, a successful build, a kernel axiom closure, and independent artifact replay are distinct claims. Record each at its own evidence level.

## Novelty and status classifications

- **Mathematical correctness:** The paper supplies a precise theorem and full proof for the XOR–AND model; the formalization source reports kernel-checked proof under standard Lean axioms. This review did not replay it.
- **Publication status:** arXiv v1 located; peer-reviewed publication status unresolved.
- **Novelty:** Potentially new exact unrestricted multiplicative-complexity lower bound for Mul_4, strengthening the prior quadratic/bilinear lower-bound setting for this function. Not evidence that a general local circuit theorem is original or subsumed.
- **Local comparison:** No direct contradiction or subsumption of the PEqualNP certificate-intersection rank theorem, distinction-deficit FPT, low-excess synthesis, regional certificates, recursive elimination, or SAT-encoding lower bounds was identified. A structural defect-budget proof pattern may be reusable after a model-specific argument.

## Coverage gaps and next review actions

- Verify the pinned n4-arxiv-v2 source commit, theorem dependency closure, and axiom output directly from the tagged repository; distinguish it from mutable main.
- Inspect Boyar–Find's exact open question and the best quadratic/bilinear multiplication lower bounds directly before making a detailed historical priority claim.
- Search for additional formalized lower bounds in Coq/Isabelle/Lean on multiplicative complexity, Boolean function complexity, formula size, and synthesis; this pass establishes one new primary result, not comprehensive coverage.
- For a potential local application, define an explicit reduction/cost inequality from the local AND/free-NOT basis to XOR–AND multiplicative complexity. Without that bridge, retain Morse as a model-specific analogy.

## Sources

Machine-readable source records for this review are in [lean-circuit-complexity-second-pass.sources.jsonl](lean-circuit-complexity-second-pass.sources.jsonl).
