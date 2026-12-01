# CDCL proof complexity and the SAT-to-circuit bridge

*Bounded literature review · 2026-12-01 · full-text review unless marked otherwise.*

## Keep three claims separate

1. **Semantic circuit lower bound:** every circuit in a stated basis/model computing a specified Boolean function has at least (s) gates.
2. **CNF encoding equivalence:** assignments to a particular encoding CNF correspond to circuits (and, where needed, to counterexamples) with the intended size bound. This requires a proved completeness direction; soundness alone is not enough.
3. **Proof-system lower bound:** a refutation of the resulting unsatisfiable CNF must contain at least (L) inference steps/clauses in a specified proof system.

A DRAT/LRAT/DRUP checker establishes that its trace refutes the exact supplied CNF. It does not establish item 2. A large checked refutation is evidence about the chosen CNF and proof language, not a lower bound on circuit size unless item 2 links every smaller circuit to a satisfying CNF assignment. Conversely, a semantic circuit lower bound does not imply long resolution/CDCL refutations of a particular encoding. Variable definitions, auxiliary variables, symmetry quotients, preprocessing and omitted topologies all affect the bridge. For exact synthesis, state both directions: an encoding model yields a valid circuit, and every permitted circuit of size at most (s) has an encoding assignment.

## CDCL and resolution: what simulations actually say

### General resolution simulation with restarts

Pipatsrisawat and Darwiche, “On the Power of Clause-Learning SAT Solvers as Resolution Engines,” *Artificial Intelligence* 175(2), 512–525 (Feb. 2011), DOI [10.1016/j.artint.2010.10.002](https://doi.org/10.1016/j.artint.2010.10.002). The article extends earlier 2009 work; the 2010 manuscript is dated 26 September. **Full text reviewed:** model and proof in §§2–5, especially Theorem 1 and Theorem 2 (paper pp. 3–6); conclusion §7 (pp. 8–9; PDF pagination varies by manuscript).

Their idealized proof system uses unit resolution, asserting clause learning, and restarts. **Theorem 1:** it p-simulates general resolution, with a refutation of size (O(n^4|Pi|)) constructed from a resolution refutation (Pi) on (n) variables; **Theorem 2:** the extended branching sequence for that simulation is constructible in polynomial time in the input CNF and given refutation. The construction learns clauses from a chosen resolution proof, forcing decisions and restarting after learned clauses. Thus this establishes existential proof-system power when branching and restart policy are chosen appropriately. It does not promise that a fixed practical heuristic, restart schedule, clause deletion policy or finite runtime reproduces the short proof. (Primary source pp. 5–6; conclusion p. 9.)

Atserias, Fichte and Thurley, “Clause-Learning Algorithms with Many Restarts and Bounded-Width Resolution,” *JAIR* 40 (2011), 353–373, DOI [10.1613/JAIR.3152](https://doi.org/10.1613/JAIR.3152); preliminary SAT 2009 version. **Full text reviewed** (Theorems 13, 17 and Corollary 18, journal pp. 369–370). Their randomized algorithms track width-(k) resolution: Theorem 13 is for the **Decision learning scheme** and gives probability at least (1/2) of finding a contradiction within (4mln(4m)n^k) conflicts/restarts when an (n)-variable formula has a width-(k) refutation of length (m). Theorem 17 treats an **arbitrary asserting learning scheme** with at most (4kmln(4knm)n^{k+1}); Corollary 18 substitutes a bounded-width proof-size estimate. These are upper bounds for specified randomized idealized algorithms, with dependence on width and proof size—not universal empirical runtime guarantees or lower bounds on circuits.

The no-restart case is materially different. The literature identifies pool resolution and resolution trees with lemmas as proof systems for restricted CDCL without restarts; a general-resolution simulation for standard no-restart solvers remains unresolved in the reviewed source (Pipatsrisawat–Darwiche conclusion). Variable-order restrictions matter too: later work reports that static and VSIDS-like decision policies do not in general simulate resolution without additional assumptions. Do not transfer the restart-enabled simulation to local solver runs as a performance theorem.

### Overhead and limits for standard learning schemes

Vinyals, Li, Fleming, Kolokolova and Ganesh, “Limits of CDCL Learning via Merge Resolution,” SAT 2023, LIPIcs 271, article 27, pp. 27:1–27:19, DOI [10.4230/LIPIcs.SAT.2023.27](https://doi.org/10.4230/LIPIcs.SAT.2023.27); full version [arXiv:2304.09422](https://arxiv.org/abs/2304.09422), submitted 19 Apr 2023. **Full text reviewed:** conference paper §§2–5 and theorems (pp. 27:3–27:13); arXiv full text for introduction and proof-system discussion.

They model standard learning schemes through merge resolution, where learned-clause derivations contain a merge literal. Their results establish a linear simulation overhead from resolution into the studied merge-resolution system, and a quadratic separation: some formulas have linear-size resolution refutations but require quadratic-size merge-resolution proofs (abstract and theorem section). This shows the polynomial overhead in the general CDCL/resolution simulation can be nonconstant and that standard learning-scheme restrictions can cost proof length. It is not a superpolynomial separation, not a bound for every solver implementation, and not a semantic circuit lower bound. They also note that decision heuristics can weaken particular CDCL variants; proof-system results quantify over legal choices within each formal model.

## Resolution lower bounds: proof length is model-relative

Ben-Sasson and Wigderson, “Short Proofs Are Narrow—Resolution Made Simple,” *JACM* 48(2), 149–169 (March 2001), first appeared at STOC 1999; author PDF [primary full text](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf). **Full text reviewed:** Theorems 3.3–3.6 and applications in §4 (journal pp. 153–159).

For a CNF (F) on (n) variables and a resolution refutation of size (S), Theorem 3.5 gives a refutation width

\[
w(F\vdash 0) \leq w(F)+O(\sqrt{n\ln S}).
\]

Therefore, a lower bound on refutation width yields a lower bound on size. For tree-like resolution, Theorem 3.3 gives (w(F ⊢ 0) ≤ w(F) + log S_T(F)); the additive initial width is part of the statement. Application: the paper derives exponential resolution size lower bounds for pigeonhole formulas through expansion-based width bounds (Corollary 4.16, p. 158; (S(PHP_n^{n+1})=2^{\Omega(n)})). These results concern ordinary resolution. They do not automatically apply to stronger systems such as extended resolution, general RAT/DRAT traces, or arbitrary proof certificates. In particular, a DRAT proof may use RAT additions that are not a resolution derivation; convert it to the target proof system or prove a direct lower bound for its proof language before using a resolution theorem.

## Exact-SAT encoding lower-bound claims: semantic function versus solver proof

Yianni and Allahyar, “A (17/7−o(1))n Circuit Lower Bound for Binary-Encoded 3-SAT,” arXiv:2611.30887v1, submitted 23 Nov 2026, [arXiv record](https://arxiv.org/abs/2611.30887), full text [HTML](https://arxiv.org/html/2611.30887v1). The arXiv record lists no venue; a Zenodo v5 deposit dated 3 Nov 2026 is a distinct earlier public version with companion Lean sources, DOI [10.5281/zenodo.23925452](https://doi.org/10.5281/zenodo.23925452). **Full text reviewed:** model and encoding §2, lower-bound proof §§3–8, particularly Theorem 1.1 and Theorem 8.2.

Theorem 1.1 is a semantic gate-count theorem for a specific complete binary encoding of 3-SAT. For (w\ge5), it uses exactly (m=2^w-1) clauses over (m) available variables, with (n=3m(w+1)) input bits. The decision function rejects identifier zero; unused variables, repeated literals/clauses, and tautologies are allowed. For arbitrary two-input Boolean gates, unrestricted depth and sharing, (C_{B_2}(F_w)\ge (17/7)n-O(n\log\log n/\log n)), with an alternate weighted-modular restriction giving ( (17/7)n-O(n/\sqrt{\log n})). The paper reports Lean proofs for its theorem. A paper-level reduction to the repository's PEqualNP marker-coded SAT language yields a (5/7-o(1))N B2 lower bound along N=2n+14m, with n+o(n) B2 encoder cost; see [the reduction audit](../reviews/binary-encoded-3sat-review.md#controlled-reduction-to-pequalnp-string-lengths). This derivation is not Lean-checked. It is not a proof-length/CDCL lower bound and does not establish completeness of a candidate synthesis encoding.

## Additional proof-system boundaries from parity and MCSP

The [2026 second pass](../reviews/cdcl-synthesis-proof-complexity-second-pass.md) adds three results whose proof systems must remain distinct. Chew–de Colnet–Slivovsky–Szeider (AAAI 2024, Theorems 1–3) show random reordered parity/Tseitin contradictions need exponentially many ordinary resolution clauses with high probability while admitting (O(n\log n))-line DRAT-minus proofs. Austrin–Risse (CCC 2023) bound SoS degree/monomial resources for their polynomial system `Circuit_s(f)` encoding a total function's De Morgan circuit-size claim; these are algebraic proof-resource bounds, not resolution or circuit-size bounds. Beame–Sun (SAT 2026, Theorem 4.10) give a polynomial simulation between `Res(+)` and nondeterministic parity-aware `CDCL(+)` on XNF, counting learned clauses, not runtime under fixed heuristics. None has an established reduction to the repository's generated synthesis CNFs. In particular, classical resolution lower bounds do not constrain arbitrary DRAT/RAT refutations unless the proof language is controlled or a simulation theorem applies.

## Repository boundary and reusable protocol

This note complements [SAT synthesis, proof certificates, formalization and PEqualNP](../topics/sat-proof-formalization.md), which covers LRAT/GRAT checker soundness and local formalization. The local result packets distinguish solver verdicts from checked traces: for example [`mid_not_16102`](../../sat-search/results/mid_not_16102/README.md) includes DRUP checks and one LRAT check, while [`templates_native`](../../sat-search/results/templates_native/rect_2026-11-27/README.md) records solver evidence without checked proof certificates. Neither status alone proves an unrestricted synthesis lower bound.

For a SAT-derived circuit exclusion, preserve and check this chain:

1. Pin the exact function/partial promise, circuit basis, fan-in, gate cost, constants, depth, sharing, output convention, and bound (s).
2. Prove the encoder's semantic completeness: each permitted size-(\le s) circuit induces an assignment satisfying the CNF. Prove soundness in the other direction by extracting a circuit from any satisfying assignment. Account for topology constraints, symmetry breaking, clauses added by propagation, and preprocessing.
3. Archive exact CNF bytes and hash. Check the UNSAT trace with an independent checker against those exact bytes; record proof format and accepted inference rules (resolution, DRAT/RAT, LRAT, etc.).
4. State the conclusion at the justified level: “this encoding CNF is UNSAT with checked certificate” plus the proved encoder bridge yields “no circuit in the pinned model of size at most (s).” A proof-length measurement alone says only how hard that CNF was for that proof system.

**Actionable reuse:** use resolution-size/width theory to explain or study proof length only when the generated proof object is resolution (or a proved simulation converts it with controlled overhead). Keep proof-size metrics separate from circuit-size metrics in SynSat. For model checking, audit topology restrictions and symmetry breakers for the completeness direction; for semantic claims, Lean can formalize the encoder-to-circuit extraction/encoding theorem independently from any DRAT/LRAT checker. Do not infer novelty or circuit lower bounds from solver timeouts or unusually long certificates.

## Source and review status

Machine-readable bibliographic records are in [`cdcl-proof-complexity.sources.jsonl`](cdcl-proof-complexity.sources.jsonl). The Haken 1985 article is not separately summarized here: Ben-Sasson–Wigderson provide the inspected proof-system statement and cite Haken's original exponential PHP bound. We did not inspect Haken's full original text in this batch. Publication venue for the Yianni–Allahyar arXiv v1 was not present in the record and remains unverified; no venue is inferred.
