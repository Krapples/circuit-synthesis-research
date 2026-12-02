# Proof-producing SAT and synthesis theorem bridges: focused follow-up

**Review date:** 2026-12-01. This pass supplements [`proof-producing-sat-certificate-systems.md`](proof-producing-sat-certificate-systems.md), [`cdcl-proof-complexity.md`](../papers/cdcl-proof-complexity.md), [`exact-synthesis-reference-encodings.md`](../papers/exact-synthesis-reference-encodings.md), and [`formalization-proof-replay-prior-art.md`](formalization-proof-replay-prior-art.md). Primary-source full text was reviewed for the findings below. No local certificate was replayed and no checker was built.

## Three separate correctness claims

For a synthesis exclusion, distinguish (A) proof-format/checker soundness for an exact CNF, (B) the semantic relation between that CNF and the intended circuit class, and (C) extraction/coverage needed to claim a circuit witness or optimum. A sound checker establishes only `CNF is UNSAT`. To infer “there is no legal circuit of size at most k,” it suffices to prove the one-way encoding implication `every legal circuit of size ≤k induces a satisfying assignment to CNF`; an exact synthesis encoding should normally prove both directions. A satisfying assignment additionally needs a checked extraction map and independent simulation. An optimum claim also needs a witness at k and exclusion of every lower budget.

## FRAT: proof-production/elaboration engineering, not a stronger conclusion

Seulkee Baek, Mario Carneiro, and Marijn J. H. Heule, “A Flexible Proof Format for SAT Solver-Elaborator Communication,” submitted 2021-09-21; TACAS 2021 version, then *Logical Methods in Computer Science* 18(2), article 3:1–3:21, published 2022-04-18, DOI [10.46298/LMCS-18(2:3)2022](https://doi.org/10.46298/LMCS-18(2:3)2022), arXiv [2109.09665](https://arxiv.org/abs/2109.09665). **Full text reviewed:** format §§1–2, elaboration algorithms §§3–4, experimental §§5.2–5.3, conclusion §7 (journal pagination 3:1–3:21).

FRAT extends the solver-to-elaborator log interface with optional RUP annotations, final clause contents, and unique clause IDs. Its elaborator reconstructs an LRAT proof, where explicit propagation and RAT hints support a simpler proof checker. The format is designed so solver authors can trade annotation effort for elaboration work. On the paper’s benchmark set, the FRAT toolchain yielded median reductions exceeding 84% in elaboration time and 94% in peak memory versus the comparable DRAT toolchain (abstract and §5.2); these are reported empirical measurements, not worst-case bounds. The paper also extends FRAT to carry PR steps; that extension is a proof-log capability, not a claim that any arbitrary trace is a valid proof.

**Mathematical limit:** FRAT is an intermediate format and toolchain optimization. The mathematical conclusion still comes from validating the elaborated LRAT proof against the exact input CNF. FRAT does not prove that a SAT encoding represents the intended circuit family, nor does it strengthen the inference from CNF unsatisfiability to a circuit lower bound. It can make large certificate workflows more practical if the SynSat solver/elaborator path adopts it, but must preserve exact formula identity and final LRAT checking.

## DRAT has specification and operational flavors

Adrián Rebola-Pardo and Luís Cruz-Filipe, “Complete and Efficient DRAT Proof Checking,” FMCAD 2018 proceedings, pp. 197–205, DOI [10.23919/FMCAD.2018.8602993](https://doi.org/10.23919/FMCAD.2018.8602993). The closely related expanded paper is “Two flavors of DRAT,” *EPiC Series in Computing* 59 (Proceedings of Pragmatics of SAT 2015 and 2018), pp. 94–110, published 2019-03-15, DOI [10.29007/lt8r](https://doi.org/10.29007/lt8r). **Full text reviewed:** FMCAD article §§II–VI, especially definitions and operational/specification distinction; publication metadata cross-checked against the proceedings record.

The paper formalizes ordinary DRAT clause additions (RUP or RAT) and deletions. It reports that common optimized DRAT checkers use an **operational** interpretation that ignores deletion instructions for unit clauses, while the paper’s reference definition uses the **specified** interpretation. The sets of accepted traces are incomparable: there are traces correct under the specification but rejected operationally, and traces accepted operationally but not correct under the stated definition. However, the paper explicitly establishes that a refutation accepted by the operational checker still implies the input CNF is unsatisfiable. Thus checker/spec mismatch is not itself evidence that an accepted operational refutation is unsound; it is a format-conformance and reproducibility issue. The authors implement a specified-semantics checker and report negligible overhead in their experiments.

**Practical implication:** certificate records should name the proof format *and checker implementation/version/semantics*, store the exact CNF bytes and hash, and distinguish “checker accepted under operational DRAT” from “trace conforms to specified DRAT.” For a mathematical UNSAT result, soundness of the actual checker semantics is the key property; for portable archival validation, specification conformance is also useful. Avoid treating a file extension or solver success line as a proof grade.

## Application to exact synthesis and local repositories

Kojevnikov–Kulikov–Yaroslavtsev’s complete binary-circuit encoding already supplies the right reference pattern: pin the basis, topologically ordered fan-in-two DAG, arbitrary fan-out, output selection, and truth-table semantics. Their optional outdegree/dependency restrictions are explicitly incomplete for unrestricted circuits (see exact-encoding note §“General binary-gate SAT encoding”). A lower-bound CNF based on a restricted topology therefore needs a separate representative-preservation theorem. This is independent of whether the CNF has a checked LRAT proof.

For SynSat, record these proof obligations separately:

1. **CNF provenance:** exact formula bytes, hash, input truth table/care set and all assumptions.
2. **Checker theorem:** accepted trace entails UNSAT for that exact parsed CNF under the specified checker semantics. For DRAT, record operational/specification flavor; FRAT should be elaborated and the resulting LRAT checked.
3. **Circuit-to-model implication:** every circuit in the claimed basis/cost/topology class with size ≤k yields a CNF model. If the CNF is a counterexample miter, prove every violating circuit yields a model. This is the direction needed to exclude circuits from UNSAT.
4. **Model-to-circuit extraction:** every CNF model yields a legal circuit; independently simulate extracted witnesses. This is required for faithful exact synthesis, SAT witness claims and upper bounds.
5. **Optimum coverage:** demonstrate a witness at k and complete exclusions for all smaller budgets, preserving topology coverage and any symmetry/pruning transformations.

No source reviewed here gives an automatic implication from proof size, solver runtime, or LRAT/DRAT validity to circuit size. These are different measures. Proof complexity can become relevant only after specifying the CNF family and proof system, and proving a circuit-to-CNF completeness bridge. Existing local exact synthesis notes and the PEqualNP checker audits retain these distinctions; this pass sharpens the DRAT semantics and FRAT workflow details without upgrading any local evidence grade.

## Source review classifications and limitations

| Source | Mathematical correctness | Publication | Local relation |
|---|---|---|---|
| Baek–Carneiro–Heule, FRAT | Full text source-reviewed; reported benchmarks not reproduced | Peer-reviewed TACAS 2021 version and LMCS 2022 journal publication | More efficient proof logging/elaboration; does not bridge CNF to circuits |
| Rebola-Pardo–Cruz-Filipe, DRAT checking | Full text source-reviewed; formal result is checker-semantic distinction plus soundness of accepted operational refutations | Peer-reviewed FMCAD 2018; expanded EPiC paper in 2019 | Require checker semantics/version in local certificate records |
| KKY SAT 2009 encoding | Existing repository full-text review covers encoding clauses and topology caveat | Peer-reviewed SAT 2009 | Complete reference encoding for its model; local encodings need their own proof |

Open: no local generated FRAT-to-LRAT pipeline was inspected; no local proof replay was performed; no theorem in this pass proves completeness of SynSat’s C++ encoder, its pruning rules, or any PEqualNP encoding. Those remain model/implementation-specific obligations.
