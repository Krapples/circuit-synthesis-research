# Luna follow-up: sharper circuit-size barriers

**Role:** Luna (bounded primary-source follow-up)
**Date:** 2026-12-01
**Scope:** original-source pass focused on barriers beyond the standard relativization / natural-proofs / algebrization summary. This note does not alter the pinned target or assign a verification grade to any repository theorem.

## Executive summary

The most relevant sharper barriers for the repository are circuit-specific oracle worlds, the locality barrier for hardness magnification, and black-box natural-proof barriers. They constrain proof *routes* rather than finite exact synthesis. In particular, none rules out a checked lower bound for one finite B2 truth table, a count-NOT convention, or a monotone/partial-promise instance. A transfer would require an explicit asymptotic family and a reduction preserving the basis, gate measure, promise, and quantifiers.

## 1. Wilson's circuit-size oracle barrier (relativization at the right scale)

**Primary source.** John S. Wilson, “Relativized circuit complexity,” *Journal of Computer and System Sciences* 31(2), 1985, pp. 169–181, DOI/ScienceDirect PII 0022-0000(85)90040-6. The publisher record and abstract were reviewed (abstract-only; no open full-text copy was used).

The abstract states two distinct recursive-oracle constructions: an oracle (B) for which Δ\(_2^{P,B}\) has circuits of size (2n+o(n)), and an oracle (C) for which (P^C) has no (n^k)-size circuits for any fixed (k), even while (NP^C=coNP^C). The first construction is the sharper circuit-size point: oracle access can make a class containing (P^{NP}) have essentially linear circuits. The second prevents reading the first as a universal collapse of all relativized worlds.

**Assumptions and non-conclusions.** These are existence statements about oracle worlds and oracle gates; they do not assert anything about the unrelativized B2 basis, ordinary nonuniform circuits, or a fixed finite truth table. They show that a proof whose oracle extension treats an oracle query as a unit gate cannot establish the corresponding unrestricted class separation. They do not show that every structural, basis-sensitive argument relativizes.

**Repository relation.** A B2/count-NOT proof that uses the actual gate semantics is not automatically blocked. To invoke Wilson, one would have to define the oracle-gate extension of the exact circuit model and show the proof remains valid there. Monotone bounds are even less directly comparable: adding arbitrary oracle gates generally destroys monotonicity, so the oracle test must preserve the monotone model rather than silently switching bases.

**Action.** Keep “relativization status open” for finite certificates and for basis-specific linear bounds. If an asymptotic theorem is proposed, write its oracle-gate version before citing Wilson/BGS.

## 2. Locality barrier for hardness magnification

**Primary source.** Lijie Chen, Shuichi Hirahara, Igor C. Oliveira, Ján Pich, Ninad Rajgopal, and Rahul Santhanam, “Beyond Natural Proofs: Hardness Magnification and Locality,” ITCS 2020, LIPIcs 151, Article 70, pp. 70:1–70:48, DOI 10.4230/LIPIcs.ITCS.2020.70. The Dagstuhl article page, abstract, bibliographic record, and stated locality result were reviewed; this is **abstract/introduction-level**, not an independent reconstruction of all theorem proofs.

The paper studies reductions that turn slightly-superlinear lower bounds for versions of MCSP or related problems into major separations. It gives instances where hardness magnification can avoid the Razborov–Rudich natural-proofs barrier: a slightly superlinear lower bound for a suitable MCSP variant implies nonexistence of natural proofs. It then identifies a **locality barrier**: the magnification target (Q) has efficient circuits when augmented with small-fan-in oracle gates, while many lower-bound methods for weak circuit models extend to circuits containing those local oracle gates. Consequently, direct adaptations of those methods are unlikely to yield the strong separation promised by magnification.

**Assumptions and non-conclusions.** The barrier is about a specific magnification setup, weak circuit classes, and locality under small-fan-in oracle augmentation. It is not a theorem that MCSP is easy, that natural proofs are impossible in every model, or that ordinary finite synthesis lower bounds cannot be proved. It does not cover arbitrary Karp/Turing reductions, exact synthesis of a fixed function, or a proof that never passes through a magnification target.

**Repository relation.** A finite B2 certificate is not a locality-barrier object. A count-NOT or monotone lower bound could become relevant only after a length-controlled reduction to a magnification problem whose local-oracle closure is explicitly shown. Monotone restrictions are not interchangeable with the weak models in the paper: record whether the oracle extension preserves monotonicity and whether NOTs are counted or free.

**Action.** If future work proposes “hardness magnification” from exact synthesis, pin the target MCSP variant, threshold, output length, promise, and local-oracle closure first. Treat a failed locality screen as route-specific, not as evidence against the finite theorem.

## 3. Black-box constructivity is itself unavoidable for NEXP lower bounds

**Primary source.** Lijie Chen, Ryan Williams, and Tianqi Yang, “Black-Box Constructive Proofs Are Unavoidable,” ITCS 2023, LIPIcs 251, Article 35, pp. 35:1–35:24, DOI 10.4230/LIPIcs.ITCS.2023.35. **Full proceedings PDF reviewed**, including Definitions 1.1/1.3 and Theorems 1.2, 1.4, 1.6, 1.8, and 1.11.

The paper strengthens Williams' constructivity equivalence. For circuit classes 𝔊 in {AC\(^0\), ACC\(^0\), TC\(^0\), NC\(^1\), NC, P/poly}, NEXP \(\not\subseteq\) 𝔊 is equivalent to a (P/\log N)-constructive property useful against 𝔊 (Theorem 1.2). Its stronger black-box theorem (Theorem 1.4) gives an equivalence, under the stated closure condition that AC\(^0\)[2] composed with 𝔊 can be simulated by polynomial-size 𝔊, between NEXP \(\not\subseteq\) 𝔊 and a randomized polylog-(N), one-sided-error property useful against average-case 𝔊 approximators. Theorem 1.6 separately proves that, for classes that efficiently compute CNFs, no deterministic polylog-(N) constructive property is useful even against polynomial-size circuits. Theorem 1.8 shows the restriction is not universal: fixed-depth AC\(^0\) has deterministic polylog-(N) properties. Theorem 1.11 says a black-box property useful against formulas of size (n^{2+\varepsilon}) bootstraps to all polynomial sizes.

**Assumptions and non-conclusions.** The results concern asymptotic NEXP/class lower bounds and promise properties over (N=2^n)-bit truth tables. They do not say that every proof of a fixed linear or superlinear lower bound is black-box, nor do they rule out finite exhaustive checking, non-black-box certificates, monotone lower bounds, or a count-NOT-specific argument. “Constructive” here is time measured in truth-table length (or randomized oracle-query time), not polynomial time in the number of variables.

**Repository relation.** This is a useful audit against overclaiming: a DRAT/LRAT/Lean proof for one B2 instance is neither a large property nor a black-box property. A local linear lower bound for PEqualNP does not imply NEXP \(\not\subseteq\) P/poly. For monotone circuits, the relevant class and function distribution must be stated; for count-NOT, the property would have to expose the exact basis and count convention.

**Action.** When a proposed proof claims a general class separation, ask whether it induces a truth-table property and whether the decision algorithm is black-box/polylog-(N). If not, this paper is not a blocker; if yes, record the exact circuit-class closure hypothesis and cryptographic status.

## 4. Tight PRF complexity and the black-box natural-proof barrier

**Primary source.** Zhiyuan Fan, Jiatu Li, and Tianqi Yang, “The Exact Complexity of Pseudorandom Functions and the Black-Box Natural Proof Barrier for Bootstrapping Results in Computational Complexity,” ECCC TR21-125 (2021; revision 2022). The ECCC abstract and revision metadata were reviewed (**abstract-only**).

The abstract reports unconditional (2n-O(1)) lower bounds and (2n+o(n)) constructions for PRFs in general B2 circuits under the existence of polynomial-size PRFs, plus analogous wire/depth results for AC\(^0\)[2] and TC\(^0\). It also introduces a black-box natural-proof barrier: a broad class of bootstrapping techniques cannot combine with black-box lower-bound proofs to obtain a breakthrough. The TC\(^0\) lower bound is obtained by extracting a black-box property from a restriction lemma, making the limitation especially relevant to restriction-based methods.

**Assumptions and non-conclusions.** The construction upper bounds are conditional on PRF existence; the cited lower bounds concern PRF families and the paper's circuit/wire/depth measures, not arbitrary explicit Boolean functions. The black-box barrier concerns bootstrapping and does not forbid non-black-box circuit lower bounds, finite synthesis, or monotone-specific arguments.

**Repository relation.** This is the closest source to the B2 setting, but its (2n\pm o(n)) PRF measure must not be transferred to the repository's gate count or count-NOT convention without a gate/wire reduction. It gives no obstruction to a finite exact certificate and no direct theorem about monotone circuits.

**Action.** Use this source only when a route invokes PRFs, restriction-derived black-box properties, or bootstrapping. Preserve the distinction between B2 gate size, wire size, depth, and monotone gate counts.

## Bottom line for the pinned research program

1. Wilson strengthens the warning that oracle-insensitive proofs cannot establish some fixed-polynomial circuit separations, but finite basis-sensitive certificates remain outside its scope.
2. Locality is a route-specific barrier for hardness magnification, not a barrier to exact synthesis.
3. Black-box constructivity results explain why a claimed NEXP/P/poly breakthrough would need a very strong property; they do not classify local B2/count-NOT/monotone bounds.
4. For every proposed transfer, pin (i) function family versus one truth table, (ii) total versus partial promise, (iii) B2/count-NOT/monotone basis and gate measure, (iv) oracle extension, and (v) truth-table length versus variable count. If any item is missing, leave the barrier comparison **open**.
