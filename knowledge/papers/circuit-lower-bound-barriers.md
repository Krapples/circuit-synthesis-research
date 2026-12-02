# Circuit lower-bound barriers and proof boundaries

*Primary-source audit · 2026-12-01. This note formalizes and extends the barrier summaries in foundations.md and synthesis-fpt.md. It focuses on what established barriers actually assume and which repository claims they do not address.*

## 1. Relativization: two recursive oracles, not an impossibility theorem

Baker, Gill, and Solovay, “Relativizations of the P =? NP Question,” SIAM Journal on Computing 4(4), 431–442 (1975), DOI 10.1137/0204037, construct recursive oracles A and B with P^A = NP^A and P^B ≠ NP^B (abstract and §1; full paper reviewed). Thus any proof technique that relativizes in the relevant sense cannot settle P versus NP: applying the technique relative to arbitrary oracle access would give a result that must hold in both oracle worlds, contradicting the two outcomes. The theorem is about oracle-insensitive proof methods and class separations. It does not say diagonalization is useless, that every argument with a diagonal step relativizes, or that exact finite circuit enumeration is impossible.

For circuit lower bounds, relativization is a property of the proof argument and its oracle extension, not of the theorem's input function. A combinatorial invariant or a finite exhaustive argument must be analyzed explicitly before classifying it. A theorem about one finite truth table has no P-vs-NP consequence merely because it was obtained by SAT/diagonal search.

## 2. Natural proofs: cryptographic assumption and exact scope

Razborov and Rudich, “Natural Proofs,” Journal of Computer and System Sciences 55(1), 24–35 (1997), DOI 10.1006/jcss.1997.1494 (STOC 1994 preliminary), define a combinatorial property C_n of n-bit Boolean functions. A useful property excludes all functions computable by the target small-circuit class; largeness means it holds for a non-negligible fraction (the paper's parameterized definition permits density δ_n); constructivity means membership can be decided efficiently from the 2^n-bit truth table. The paper's basic P/poly naturalness takes property testing in time polynomial in truth-table length and density at least inverse-polynomial in that length, with usefulness against P/poly (§2, pp. 25–27).

Theorem 4.1 (§4, p. 31) says there is no P/poly-natural proof against P/poly unless every polynomial-time PRG G:{0,1}^k→{0,1}^{2k} has distinguishing circuit complexity below 2^{k−o(k)} (OCR of exponent; formally the text states H(G_k) < 2^{k-o(k)} for every such generator). In particular, if 2^{n^ε}-hard functions exist for some ε>0 in the sense used to construct PRGs, then no P/poly-natural proof establishes superpolynomial circuit lower bounds against P/poly. This is a conditional cryptographic barrier. Separately, their Theorem 4.5 / Corollary 4.6 (pp. 32–33) give unconditional natural-proof limitations for the explicit discrete-log hard-bit family at half-exponential and larger circuit-size regimes, with the precise conclusion depending on the size function t(n).

A consequence depends on all three ingredients: the lower-bound proof must naturalize to a useful property; the property must be large; and it must be constructive in the stated truth-table sense. The paper explicitly excludes unlimited counting/diagonalization from what its natural-proof barrier concludes and notes that monotone lower-bound arguments lack a satisfactory general analogue of largeness over random monotone functions (§2, pp. 26–27). Therefore do not label a proof “blocked” merely because it is combinatorial, uses a certificate, or recognizes a finite hard object.

Repository comparison:
- A DRAT/LRAT/Lean certificate for one finite size exclusion does not by itself define a large, efficiently decidable property of n-variable truth tables useful against all small circuits. The barrier is not a restriction on certificate checking.
- The local PEqualNP lower bounds currently documented are linear in description length, over particular encodings and circuit bases. They do not establish NP ⊄ P/poly or superpolynomial circuit hardness. If a future argument yields such a consequence via a natural property, evaluate the three conditions directly.
- A specific explicit function lower bound may avoid the barrier by a non-natural proof, a property that is not large/constructive, or a cryptographic assumption failure. “Explicit” alone neither proves nor avoids naturalness.

## 3. Algebrization: stronger oracle test than relativization

Aaronson and Wigderson, “Algebrization: A New Barrier in Complexity Theory,” STOC 2008, 731–740; journal version ACM Transactions on Computation Theory 1(1), Article 2:1–2:54 (2009), DOI 10.1145/1490270.1490272; ECCC TR08-005. Full text reviewed, especially definitions and §§1–5. For an oracle A, give algorithms access also to low-degree extensions Ã over finite fields (or in variants over rings/integers). Under their Definition 2.3, an inclusion C⊆D algebrizes if C^A⊆D^Ã for every A and every allowed low-degree extension; a separation algebrizes if C^Ã⊄D^A for every such pair. The directions are deliberately asymmetric (paper §2, pp. 8–9).

Their oracle separations show that several major inclusions/separations, including NP versus P and NEXP versus P/poly, cannot be established by algebrizing techniques (Theorem family in §5; summary pp. 2–3). At the same time, many known arithmetization-based results do algebrize, including IP=PSPACE, MIP=NEXP, and selected circuit lower bounds such as PP not in polynomial-size circuits and PromiseMA lower bounds (§3). Thus algebrization is a barrier for specified central separations, not a blanket ban on algebra, polynomial methods, or circuit lower bounds.

For repository research, an algebraic-degree argument is not thereby “algebrizing.” Algebraic degree of Boolean functions and the oracle-extension proof test are distinct uses of algebra. To classify a proposed argument, one must define the oracle version of its classes, extend the proof and its circuit/function construction to arbitrary low-degree oracle extensions, and check whether the claimed implication survives. Existing finite degree certificates have no such analysis, so their algebrization status remains open rather than failed.

## 4. MCSP and meta-complexity: reduction barriers depend on variant

Kabanets and Cai, “Circuit Minimization Problem,” STOC 2000, pp. 73–79, define single-output MCSP on a complete truth table and a binary size threshold. Their Theorem 15 (§3, pp. 77–78) shows that NP-hardness under a “natural” Karp reduction from SAT—output truth-table length polynomially related to source instance size and output length depending only on source length—would imply an explicit family in E of superpolynomial circuit complexity; unless NP⊆SUBEXP, it gives a family with 2^{n^ε} complexity for some ε>0 infinitely often. This is a conditional consequence of that reduction form, not a theorem that MCSP is not NP-hard.

Murray and Williams, “On the (Non) NP-Hardness of Computing Circuit Complexity,” preliminary CCC 2015 and Theory of Computing 13(4), Article 4 (2017), DOI 10.4086/toc.2017.v013a004, strengthen the warning for simple reductions: their theorem rules out NP-hardness for standard total single-output truth-table MCSP under specified local projection reductions unless corresponding strong circuit lower-bound consequences hold (see the local-projection and natural-reduction theorems summarized at synthesis-fpt.md §4). The restrictions on reductions matter. Neither paper rules out arbitrary polynomial-time reductions, proves MCSP ∉ P, or applies unchanged to partial MCSP, multi-output MCSP, restricted-depth/circuit-basis MCSP, or exact synthesis of fixed small functions. Kabanets–Cai's version uses unrestricted Boolean circuit size; Murray–Williams' precise theorem includes its own MCSP and reduction definitions and should be checked before transferring.

The meta-complexity lesson is that a hardness proof for a problem whose instances encode truth tables can sometimes be converted into an explicit hard function. Any use of an MCSP barrier must pin: total versus partial function; single versus multiple outputs; gate basis/fan-in and size convention; truth-table encoding; reduction type; and whether the reduction's output length depends only on the source length. An encoding with promise or invalid-string behavior may be a different problem.

### Approximation-method localizability (Pich, arXiv 2022)

Jan Pich, *Localizability of the approximation method*, arXiv:2212.09285v1 (2022), full 30-page text reviewed at Definitions 1–6 and Theorems 2–5; publication venue remains unverified. For a legitimate approximation model, Theorem 2 gives general-circuit distance caps \(\rho(f,\mathcal M)=O(n_0n)\) and distributional \(\rho(f,\mathcal M,\mathbf x)\le12(n_0+1)\), under NOT/AND₂/OR₂ with exact NOT approximation. Theorem 3 shows that a distance lower bound \(\rho(f,\mathcal M)\ge s\) localizes to circuits augmented with `k` arbitrary arity-`m` oracles: it excludes size \(s-O(knm)\); 0-projectivity with literal-bottom oracle inputs or projectivity for arbitrary placement improves the loss to \(O(km^2)\). Theorem 5 gives the constant-depth counterpart: a depth-restricted distance lower bound \(\rho_{O(d^2)}(f,\mathcal M)\ge s\) excludes depth-`d` circuits of size `s−poly(kdn(2^{⌈m/d⌉}+1))` with `k` arbitrary arity-`m` oracles.

These are limits on what the **approximation-distance method** can combine with certain bounded-arity-oracle hardness-magnification frameworks. They do not rule out all magnification, all lower-bound methods, or direct finite-function circuit arguments. The quantity is a cover number of approximation-error sets, not certificate-matrix rank or DAG excess; no transfer to the repository’s `rank(H)≤3e−1`, regional port decomposition, or exact synthesis follows. Full model and proof-scope details are in the [Luna Pich review](../reviews/pich-localizability-fulltext-luna-followup.md).

## 5. Proof complexity is a separate axis

A lower bound on SAT proof length concerns the difficulty of deriving contradiction from a particular CNF in a specified proof system (resolution, bounded-width resolution, DRAT/LRAT, etc.). A circuit-size lower bound concerns the minimum gates for a Boolean function over a stated basis and circuit model. One does not imply the other without a reduction theorem connecting the object, proof system, and size measure.

Accordingly, proof-producing SAT can certify an exact finite encoding exclusion while the general semantic lower-bound question remains open. Conversely, an asymptotic semantic circuit lower bound need not yield a short refutation of a chosen synthesis encoding. The repository's SAT proof packets, finite exact-circuit certificates, Lean transformations, and PEqualNP semantic circuit theorems should carry separate evidence classifications.

## 6. Repository barrier audit

| Internal result class | What the surveyed barriers say | Current classification |
|---|---|---|
| Finite truth-table minimum / UNSAT certificate | None of the cited theorems forbids finite exhaustive verification or proof checking | Outside the stated general asymptotic barrier absent a demonstrated reduction |
| PEqualNP-specific semantic lower bound | Must keep exact string encoding, basis, gate count, and asymptotic quantifiers explicit | Current linear bounds do not imply NP⊄P/poly; naturalness/algebrization has not been shown |
| Explicit B2 function bounds (e.g. 17/7−o(1) for a binary 3-SAT encoding; 4n−O(log n) for an explicit P function) | Theorem 4.1 concerns natural properties yielding superpolynomial bounds; algebrization concerns particular class separations/oracle extensions | Linear bounds are below the natural-proofs superpolynomial threshold; classify each proof only after testing naturalness and its relativized/algebraic-oracle extension |
| MCSP claims | Kabanets–Cai and Murray–Williams restrict consequences of specific natural/local reductions | Do not infer hardness or non-hardness from finite exact synthesis; reduction variant essential |
| Proposed natural proof route | Conditional PRF/strong-function assumption plus constructive, large, useful property | Screen the actual property and cryptographic assumption; a failed screen is a route-specific limitation |
| Proposed degree or restriction argument | Algebrization is not synonymous with algebraic degree | Open until the proof is lifted to algebraic oracle model and tested against source definitions |

### Actionable audit template

The [Luna circuit-barrier follow-up](../reviews/barriers-luna-followup.md) adds Wilson's
circuit-size oracle worlds, the hardness-magnification locality barrier, Chen–Williams–Yang's
black-box constructivity theorems, and Fan–Li–Yang's PRF/bootstrapping barrier. These screen
asymptotic proof routes. They do not block finite exact B2 certificates or imply a result for local
count-NOT/monotone models without a reduction that preserves the target family, basis, promise, and
size measure. Wilson and Fan–Li–Yang remain abstract-only in the follow-up; theorem-level claims
must retain that review grade.

For each proposed asymptotic proof, record:
1. Exact target: one function, a family, a language, P versus NP, or NP versus P/poly; state gate basis and size.
2. Relativization test: does the proof remain valid relative to an arbitrary oracle? If yes, it cannot resolve P versus NP in the usual sense by Baker–Gill–Solovay.
3. Naturalness test: identify property C_n, useful circuit class, density lower bound, and truth-table membership algorithm. Do not equate polynomial time in n with polynomial time in the 2^n-bit truth table.
4. Cryptographic assumption: state the PRG/PRF hardness premise exactly; do not state the conditional theorem as unconditional.
5. Algebrization test: define A and Ã, query-length convention, extension degree, and oracle directions; show whether proof survives.
6. MCSP reduction test, if relevant: identify exact MCSP variant and reduction family; prove output length/parameter behavior.
7. Proof system: distinguish checked UNSAT size from circuit size and state the certificate checker theorem.

Full-text source status, exact identifiers, publication status, and novelty relevance are in circuit-lower-bound-barriers.sources.jsonl. The primary source versions reviewed are listed there.
