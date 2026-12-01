# Second-pass review: readability, recognition hardness, and formula-shrinkage boundaries

**Review date:** 2026-12-01. **Scope:** read-k/read-once formula recognition and compact representations, with relevance to synthesis from monotone formulas and certificate families. This is a targeted supplement to the existing read-k and restriction reviews, not an exhaustive survey. The full Kozachinskiy arXiv text and the full Elbassioni–Makino–Rauf author manuscript were reviewed at theorem and proof-section level. No implementation or local proof was run.

## Exact results added by this pass

### Read-once recognition has a sharp representation boundary

Alexander Kozachinskiy, “Recognizing Read-Once Functions from Depth-Three Formulas,” CSR 2018, LNCS 10846, pp. 232–243; expanded journal version, *Theory of Computing Systems* 64(1), 3–16 (2020), DOI [10.1007/S00224-019-09923-1](https://doi.org/10.1007/S00224-019-09923-1). Preprint: arXiv:1802.03815v2, 2018-07-09. The full arXiv text was reviewed: Theorems 1.2–1.3 and Corollary 1, §3 proof (including Lemmas 1–6), and §4 reduction.

Definitions: read-k means each variable occurs at most k times among leaves of a monotone AND/OR formula; read-once is a property of the Boolean function if it has some such representation. The input representation therefore changes recognition complexity.

* **Polynomial case (Theorem 1.2):** Given `C OR D`, where `C` is a read-once monotone CNF, `D` is a read-once monotone DNF, and every variable in `C` also occurs in `D`, deciding whether the represented function is read-once is polynomial-time. The proof characterizes minterms of `C OR D` as left or right sets, uses the Gurvich intersection-one criterion, and tests whether a candidate minterm/maxterm pair can share two variables. The pivotal subroutine decides `C -> D` by reducing its negation to satisfiability of a read-2 CNF.
* **Hard case (Corollary 1, via Theorem 1.3):** It is coNP-complete to decide whether `Psi AND D_n` computes a read-once function, where `Psi` is a monotone depth-three AND-OR-AND read-once formula and `D_n = OR_i (x_i AND y_i)`. The whole input is depth three and read-two. Theorem 1.3 proves the related tautology problem `Psi -> D_n` coNP-complete by a reduction from CLIQUE, then fresh variables and the intersection-one characterization yield the recognition corollary.

This improves earlier representation-specific hardness: the paper reports Elbassioni–Makino–Rauf depth-four/read-two hardness and Gurvich's depth-three construction without the same read-two restriction on the CNF side. It also gives a tractable `C OR D` case under read-once and variable-coverage assumptions. The authors explicitly leave open removal of the variable-coverage condition. It is recognition of a monotone formula's function, not unrestricted minimum circuit synthesis; the result does not imply hardness or tractability for arbitrary complete truth-table input.

### Readability reductions from structured monotone DNF

Elbassioni, Makino, and Rauf, “On the Readability of Monotone Boolean Formulae,” *Journal of Combinatorial Optimization* 22(3), 293–304 (2011), DOI [10.1007/s10878-009-9283-0](https://doi.org/10.1007/s10878-009-9283-0). The author manuscript was reviewed, especially Theorems 3–5 and their constructive recurrences (journal pagination may differ; manuscript pp. 5–8).

For an irredundant interval DNF of `m` terms, Theorem 3 constructs an equivalent formula with readability `O(log^2 m)`. The algorithm recursively splits intervals around a balanced variable; the intersecting subproblem is split by term order and common variables are factored. This is a structural variable-occurrence compression, not gate sharing.

For a monotone DNF that is `(p,q)`-intersecting—every `p` distinct terms have intersection size at most `q`—Theorem 4 constructs a read-`(p+q-1)m^(1-1/(q+1))` equivalent formula in polynomial time, of depth at most `q` (manuscript pp. 6–7). The recurrence repeatedly chooses a high-degree variable, separates terms containing it, and recurses after fixing it, reducing `q`; Jensen's inequality bounds the accumulated readability.

For a monotone `k`-DNF with `m` terms and each term width at most `k`, Theorem 5 constructs in polynomial time an equivalent depth-three formula with readability at most `2k m^(1-1/k)` (manuscript p. 8). It repeatedly extracts a sunflower, represents its common-core/petal contribution compactly, and recurses; the sunflower lemma ensures a large enough collection.

These are useful only when the input is a monotone normal form with the stated intersection/width/order structure. They can convert structured certificate hypergraphs into low-read formulas, but do not give a general circuit gate-count bound: repeated variable occurrences are not shared gates, and a formula's output may be larger than a shared DAG's gate count.

## Formula shrinkage: no DAG transfer found

The prior post-Tal audit remains the relevant theorem survey. The classical Håstad/Tal bounds and later high-probability or random-projection results shrink **formula trees**. Their accounting relies on separate child subformulas and cannot be applied nodewise to a shared DAG without charging multiple consumers. Comparator-circuit shrinkage is a specialized bounded-fan-out analogue; its wire-removal and reduced-core lemma are model-specific. This pass found no theorem converting arbitrary binary-DAG excess `e = B-m+1` into a restriction shrinkage bound.

## Implications for local research

1. Use the polynomial read-once-recognition algorithm only when the function is supplied in the exact `C OR D` input form and all assumptions hold; it can be a safe preprocessor for selected monotone instances.
2. Certificate families represented as monotone DNF may admit constructive formula-readability compression when bounded intersection, bounded term width, or interval structure is proved. Any application must count the output formula's occurrences and separately compare its gate count to the current shared circuit.
3. The intersection-one criterion underlies both the recognizer and zero-sharing region analysis, but hardness at depth-three/read-two shows that access to a compact formula description alone need not make recognition easy. It does not contradict local certificate-rank claims.
4. For excess-FPT and random restriction work, the open bridge remains: either prove a restriction-aware small representation for each bounded-excess DAG or establish a canonical conversion to trees with an explicit overhead. Readability bounds do not supply that conversion.

## Evidence classification

| Result | Correctness review | Publication status | Relevance / limitation |
|---|---|---|---|
| Kozachinskiy Theorem 1.2 | Full preprint algorithm and lemmas reviewed; not independently implemented | CSR 2018 proceedings; expanded peer-reviewed journal paper, 2020 | Polynomial recognition for one structured representation with read-once and variable coverage conditions |
| Kozachinskiy Theorem 1.3 / Corollary 1 | Full reduction and theorem statement reviewed; not independently reconstructed | Same | coNP-complete recognition for specified depth-three read-two formula representation |
| Elbassioni–Makino–Rauf Theorems 3–5 | Full author manuscript constructive arguments reviewed | Peer-reviewed 2011 journal article | Structured DNF-to-formula occurrence compression, not shared circuit synthesis |
| Arbitrary DAG shrinkage by excess | No theorem identified in this bounded pass | Open search question | No transfer justified |

## Search and citation trail

Searched equivalent terms for readability, read-two recognition, minterm/maxterm intersection, read-k monotone formula, and shrinkage under restrictions; checked author-hosted/arXiv full text, DOI/publisher metadata, DBLP proceedings records, and citations to Gurvich and Elbassioni–Makino–Rauf. The source sidecar records URLs, review scope, publication history, correctness status, and local-model limits. Search silence on arbitrary DAG shrinkage is not a novelty claim.
