# Read-k formula sensitivity bounds and their current status

**Review date:** 2026-12-01. **Scope:** full published MFCS text by Bafna, Lokam, Tavenas and Velingker, including definitions and Theorems 1–4 / proof sections 3–5; full Huang Annals article checked for the cube theorem and sensitivity consequence. This is a focused addition to the existing formula-readability and Jukna semantic read-k reviews.

## Exact read-k results

Mitali Bafna, Satyanarayana V. Lokam, Sébastien Tavenas and Ameya Velingker, “On the Sensitivity Conjecture for Read-k Formulas,” *41st International Symposium on Mathematical Foundations of Computer Science (MFCS 2016)*, LIPIcs 58, Article 16, pp. 16:1–16:14, published 2016-08-19, DOI [10.4230/LIPIcs.MFCS.2016.16](https://doi.org/10.4230/LIPIcs.MFCS.2016.16). Full published text reviewed; ECCC TR16-132 is the preceding report/version. Here read-k counts occurrences of primary variables (positive or negated) among formula-tree leaves. A regular AND/OR formula is a layered tree with one gate type and common fan-in per layer; every internal gate must compute a nonconstant function in Theorem 2.

* **Theorem 1, p. 16:3:** for a function on `n` essential variables computed by a regular read-`log n` AND/OR formula whose bottom fan-in is at least `log² n`, sensitivity satisfies `s(f) = Ω̃(bs(f)^{1/4})` (logarithmic factors are hidden).
* **Theorem 2, p. 16:3 (restated as Theorem 16, p. 16:6):** for constants `k,d`, any regular read-k AND/OR formula of depth d with nonconstant internal gates satisfies `s(f)=Ω_{k,d}(sqrt(bs(f)))`; the constant deteriorates rapidly with k and d.
* **Theorem 3, p. 16:3:** a read-once formula with symmetric gates computing a function dependent on all n variables has `s(f)≥sqrt(n)`; the proof establishes the sharper two-sided bound `s_0(f)s_1(f)≥n` (Theorem 13, pp. 16:5–6).
* **Theorem 4, p. 16:3:** every function on n essential variables computed by a read-k DNF satisfies `s(f)≥n^{1/3}/(k+2)`.

The proof methods are specialized. For regular AND/OR formulas, randomized literal negations plus the Lovász Local Lemma produce a functionally equivalent form in which satisfying assignments have large Hamming weight, yielding sensitivity bounds. When bottom fan-in is small, layer switching moves a large-fan-in layer toward the leaves, with a transformed read multiplicity tracked explicitly. The paper's auxiliary **parse-read** parameter counts how often a variable occurs in a parse tree and is distinct from ordinary read-k. The DNF argument also uses minimality of the chosen read-k DNF and bounds one-sided certificate size using fan-in products.

## Later theorem and correct classification

Hao Huang, “Induced Subgraphs of Hypercubes and a Proof of the Sensitivity Conjecture,” *Annals of Mathematics* 190(3) (2019), 949–955, DOI [10.4007/annals.2019.190.3.6](https://doi.org/10.4007/annals.2019.190.3.6). The full published article was reviewed. **Theorem 1:** every induced subgraph of the n-dimensional cube with `2^{n−1}+1` vertices has a vertex of degree at least `sqrt(n)`. Via the established Gotsman–Linial characterization, every Boolean function satisfies `s(f)≥sqrt(deg(f))`, resolving the sensitivity conjecture in general.

Therefore the Bafna et al. claims that the conjecture holds for their read-k subclasses are no longer a frontier extension of the conjecture. Their numerical/read-structure bounds remain potentially stronger within those subclasses: in particular, the constant-depth constant-read theorem gives the exponent `1/2` in block sensitivity, while the general sensitivity theorem plus standard degree/block-sensitivity relations gives a weaker universal polynomial exponent. The read-k paper's specialized LLL and switching proof may remain useful as a technique, but not as a proof that the conjecture itself is open or newly solved for those classes.

## Transfer boundary to circuit synthesis

Ordinary read-k is a formula-tree leaf-occurrence bound. It does not count gate fan-out, repeated DAG edges, or edge excess. Regularity, depth, and bottom-fan-in conditions are mathematical hypotheses, not optional normal forms: the paper notes that naive replication to regularize can increase the read multiplicity. Jukna's monotone semantic read-k instead constrains selected formal-polynomial shadows of prime implicants; that is yet another parameter.

Sensitivity and certificate complexity are related function invariants, so these results may provide sanity checks for functions with certified read-k formula representations. They do not yield a lower bound on the number of gates in unrestricted shared DAGs or on certificate-intersection matrix rank. A local application needs a proved conversion from the candidate DAG to a formula with controlled leaf count/read multiplicity, and must account for any unfolding blowup. No such conversion follows from `e=B-m+1` alone in the reviewed sources.

## Classifications and follow-up

| Result | Mathematical status | Publication status | Local relation |
|---|---|---|---|
| Bafna et al. read-k sensitivity bounds | Published theorem statements and proofs source-reviewed; not independently reconstructed | Peer-reviewed MFCS 2016; ECCC TR16-132 antecedent | Stronger special-class sensitivity bounds and LLL/switching methods; formula parameters only |
| Sensitivity conjecture for all Boolean functions | Established; Huang cube theorem and implication reviewed | Peer-reviewed *Annals of Mathematics* article, 2019 | Supersedes the open-conjecture motivation; supplies no circuit synthesis bound |
| Read-k-to-DAG-excess equivalence | No such equivalence established | Open transfer question | Do not identify formula leaves, Jukna shadows, ports, fan-out, and excess |

Search/citation trail: ECCC TR16-132, LIPIcs proceedings, author/institution pages, and the Huang Annals paper were checked. The older theorem is retained as evidence and for its stronger restricted bounds; it is classified as a special-case refinement after the universal sensitivity theorem, not as an open conjecture result.
