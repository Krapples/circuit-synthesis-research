# Partial-function synthesis and MCSP prior-art audit

**Scope:** partial Boolean specifications, exact synthesis with don’t-cares, and adjacent partial-MCSP hardness. This review separates the specification encoding and circuit model at each result. It does not transfer a theorem solely because both settings are called “partial synthesis.”

## Main conclusion

The strongest direct local comparison is not Ilango’s explicit ternary-table ETH bound; it is the sparse-example Partial-MCSP problem studied by Ilango, Loff, and Oliveira, together with the repository’s narrower monotone zero-sharing reduction. Sparse labels can be exponentially shorter than a full ternary truth table and can express a promise domain by listing only relevant inputs. The local reduction additionally proves hardness at the endpoint of its own sharing parameter, (s=0), while forcing every input and supplying the exact hitting number. This is a distinct internal refinement; the external general Partial-MCSP hardness does not itself prove those structural properties.

Conversely, the complete-frontier FPT result takes a total function given by every row of its truth table. Its running time is (g(s)L^{O(1)}), (L=2^m). The local sparse partial-label hardness reduction has polynomial-size input in the hypergraph size, whereas writing all (2^m) rows can be exponentially larger. Thus the partial hardness result does not contradict complete-table FPT. The term “promise function” should be used carefully: a finite list of labeled examples defines agreement only on that listed domain, while an externally promised input set given by a succinct predicate may have a different input model and is not covered automatically by either result.

## Local targets and parameters

### Sparse partial monotone synthesis

`sat-search/NOTES_SYNTHESIS_FOLLOWUP.md`, “Hardness at zero sharing,” starts from hypergraph two-colorability. It duplicates each vertex with a private partner and adds the corresponding two-element edge. On (M) variables it lists positive rows with exactly one zero and negative rows whose zero sets are hyperedges. The construction has polynomially many labeled rows. For each input, paired positive/negative labels give a singleton directional distinction, forcing every input to be read and yielding exact hitting number κ = M. The binary gate budget is (b=M-1); with all (M) inputs required, connectivity forces a read-once formula, so the local sharing allowance (s=b+1-κ) is zero.

A proper two-coloring yields an AND-of-two-color-class-conjunctions formula consistent with the labels. Conversely, the read-once formula’s top-level OR subtrees induce a coloring, and every negative hyperedge must meet both colors. The local note concludes that arbitrary partial monotone synthesis is para-NP-hard in (s), even when κ is supplied and (s=0), unless P=NP. This is a result about sparse labeled rows and the local monotone circuit/gate-budget model. It is not a hardness result for complete truth tables, signed circuits, or an arbitrary promised domain predicate.

The same note includes a separate sparse Set Cover special case: one positive all-ones row and one negative row per universe element force the circuit to read a cover; if the distinct support size is (m), at least (m-1) binary gates are needed and an AND of a minimum cover attains it. This shows that computing the exact hitting number may already be hard. It should not be conflated with the zero-sharing hypergraph-coloring result, which supplies the stronger endpoint κ=M and fixes the sharing allowance to zero.

### Complete-frontier FPT

`sat-search/NOTES_COMPLETE_FRONTIER.md` specifies complete, explicit truth tables of nonconstant functions with every declared primary essential. The local model is a connected trimmed single-output fan-in-two AND/OR circuit, with optional counted NOTs. For (m) essential inputs, (B) binary gates and (q) NOTs, excess/overhead is (e=B-m+1) and signed cost is (m-1+e+q). The frontier theorem gives (g(s)L^{O(1)}) time for allowed overhead (s=e) or (e+q), with (L=2^m) the full table length. The proof uses complete cofactor semantics to merge equal residual obligations and reject unequal collisions.

The full-table hypothesis is doing mathematical work in its state transitions: each selector slot of a nonconstant residual is reachable under completeness. The note explicitly leaves the partial-label hardness result intact. No sparse or partial specification can be passed to this theorem by filling unobserved rows arbitrarily without changing the decision problem: an extension may be much easier or harder than consistency with the original labels.

## Primary external results

### 1. Ilango: explicit partial tables and ETH lower bounds

Rahul Ilango, “Constant Depth Formula and Partial Function Versions of MCSP are Hard,” FOCS 2020, pp. 424–433, DOI [10.1109/FOCS46700.2020.00047](https://doi.org/10.1109/FOCS46700.2020.00047). Full proceedings text reviewed, especially definitions and Theorem 3 / pp. 426–430. Expanded journal version: *SIAM Journal on Computing* 53(6) (2024 issue; published online 2022), DOI [10.1137/20M1383562](https://doi.org/10.1137/20M1383562); the theorem review here follows the conference text.

The paper defines ((\mathcal C)\)-MCSP\(^*\) on a partial truth table (T\in\{0,1,*\}^{2^n}) of length (N=2^n), asking whether a size-(s) ΢-circuit agrees on all defined rows (pp. 425–426). Theorem 3 states that ETH rules out a deterministic (N^{o(\log\log N)})-time algorithm for general MCSP\(^*\), and also for deciding consistency with a monotone read-once formula (p. 427). The reduction is from (2n\times 2n) Bipartite Permutation Independent Set. Its “reverse gate elimination” argument recovers a canonical OR structure from a small circuit (pp. 427–430). This is a conditional time lower bound for a **full-length ternary table**, not an unconditional NP-hardness theorem for the sparse-list input, and it is not parameterized by the local sharing allowance.

For its general-circuit variant, gates are fan-in-two AND/OR and NOT; the size counts AND/OR gates, so NOT gates are free (p. 427). This free-NOT cost differs from the local complete-frontier signed measure.

The paper explicitly contrasts its full ternary-table encoding with a list of specified input/output pairs, which can be exponentially more concise; the latter version is known NP-complete by deterministic many-one reductions, while the reductions to the full-table variant are constrained by that encoding gap (pp. 425–426, 427). The result does not establish that every sparse-label hard instance remains hard when padded into a full table of the same parameter regime.

Separately, the paper proves fixed-depth formula minimization hardness under randomized quasipolynomial-time reductions. Its formula model has depth (d\ge2), NOT gates, and unbounded-fan-in AND/OR gates (Theorem 1, p. 425). This does not imply hardness for unrestricted shared gate DAGs under the local basis/cost or excess parameter.

### 2. Ilango, Loff, Oliveira: sparse labeled examples, partial MCSP, and promise domains

Rahul Ilango, Bruno Loff, Igor C. Oliveira, “NP-Hardness of Circuit Minimization for Multi-Output Functions,” CCC 2020, LIPIcs 169, Article 22, pp. 22:1–22:36, published 2020-07-17, DOI [10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22). Full proceedings text reviewed, especially definitions pp. 22:3–22:5 and Section 3.3 / pp. 22:15–22:18.

Their Partial-MCSP input is ((1^n,\mathcal P,s)), where Π is a collection of labeled examples ((x_i,b_i)in\{0,1\}^n\times\{0,1\}); acceptance means some Boolean circuit of size at most (s) agrees with every pair (Definition 2, p. 22:4). This is a **sparse/list specification**, equivalently a partial function on the set of listed inputs. Their size-zero convention treats an input wire as cost zero; the gate set in the proof is AND, OR, NOT, and circuit size is number of operations. Section 3 gives a self-contained deterministic reduction: first a randomized reduction from bounded Set Cover to minimum discrete complexity, then a deterministic reduction from that problem to Partial-MCSP (pp. 22:15–22:18). The latter maps a ground set (V), generator sets β, and target subset (A\subseteq V) to labeled examples ((v^\uparrow,1_{A}(v))), preserving optimum exactly (Lemma 13, p. 22:17). Combined with cited learning-theory arguments, the paper identifies deterministic NP-hardness of Partial-MCSP; it does not state the local monotone (s=0), every-input-essential refinement.

This is the closest published input-model match to the local list of labels. It uses general AND/OR/NOT circuits and arbitrary sparse example lists; it does not impose monotonicity, read-once structure, exact hitting number, or bounded sharing. Its exact agreement predicate is promise-like only in the informal sense that values are required on a subset. If a promise domain is given by a succinct circuit or other predicate, that description is a different instance encoding and may alter complexity.

The same paper’s Multi-MCSP uses an explicit complete vector-valued truth table of length (m2^n) and a single shared circuit producing all output components (Definition 1, p. 22:4). Theorem 4 proves NP-hardness under many-one randomized polynomial-time reductions (p. 22:6). This is total multi-output optimization; it should not be cited as a partial single-output hardness theorem. The paper also supplies a deterministic polynomial-time search-to-decision reduction for Partial-MCSP given a decision oracle (Section 3.4, pp. 22:18–22:19), useful for studying witness extraction but not an FPT result.

### 3. Kristensen–Miltersen: partial OBDD completion

Jesper Torp Kristensen and Peter Bro Miltersen, “Finding Small OBDDs for Incompletely Specified Truth Tables is Hard,” ECCC TR06-004, January 6, 2006. Full report reviewed. [ECCC record](https://eccc.weizmann.ac.il/report/2006/004/), [PDF](https://eccc.weizmann.ac.il/report/2006/004/download/).

They fix a variable order and define an explicit ternary table (f:\{0,1\}^k\to\{0,1,\bot\}) of length (2^k); the task asks if a consistent OBDD has fewer than a given number of decision nodes (pp. 1–2). Theorem 1 reduces graph (K)-coloring to such a table and an OBDD threshold ((2K+2)n^2+4n) for (n=2^k) vertices, proving NP-completeness (p. 2). The paper notes that fully specified fixed-order OBDD minimization is polynomial, so don’t-cares change the problem (p. 1). This is an exact, strong caution about **partial specification**, but the representation class is ordered decision diagrams and the objective is node count, not an arbitrary fan-in-two AND/OR/NOT DAG or the local excess.

### 4. Pitt–Valiant: foundational learning hardness, not verbatim synthesis theorem

Leonard Pitt and Leslie G. Valiant, “Computational Limitations on Learning from Examples,” *Journal of the ACM* 35(4), 965–984 (1988), DOI [10.1145/48014.63140](https://doi.org/10.1145/48014.63140). The local note cites Lemma 4.2 and adapts a read-once/hypergraph-coloring idea. Treat the circuit minimization consequence as the repository’s reduction, not as a theorem stated verbatim in Pitt–Valiant: their paper is about learnability from examples. The relevant citation trail is also discussed by Ilango–Loff–Oliveira, pp. 22:12–22:13, who distinguish learning hardness from Partial-MCSP and note that deterministic NP-hardness is implicit in prior learning-theory sources.

## Comparison matrix

| Problem/input | Specified domain | Representation size | Target/model and measure | Established result | Relation to local FPT/hardness |
|---|---|---:|---|---|---|
| Local complete-frontier synthesis | All (2^m) inputs | (L=2^m) | Single-output fan-in-two AND/OR; optional counted NOT; gate overhead (s=e) or (e+q) | Local (g(s)L^{O(1)}) algorithm/theorem | Total table; partial hardness does not contradict it |
| Ilango MCSP\(^*\) | Arbitrary subset encoded by `*` rows | (N=2^n) ternary symbols | General circuit gate-size decision; separate monotone read-once formula consistency | ETH: no deterministic (N^{o(\log\log N)}) | Full table encoding; not local excess-parameter result |
| Ilango–Loff–Oliveira Partial-MCSP | Listed examples only | (O(n|\mathcal P|)) bits plus unary arity/budget | General AND/OR/NOT DAG, gate count | NP-hardness (deterministic result via stated prior-art chain and self-contained reduction framework) | Closest encoding match; lacks local monotone/mandatory-input/(s=0) restrictions |
| Local sparse monotone hardness | Listed rows only | Polynomial in hypergraph size | Fan-in-two monotone AND/OR; all (M) inputs mandatory; (b=M-1), (\kappa=M), sharing (s=0) | Local reduction from hypergraph 2-colorability | Strong endpoint refinement; correctness/novelty remain governed by local record |
| Kristensen–Miltersen partial OBDD | All (2^k) positions, some `\bot` | Explicit ternary table | Fixed-order OBDD decision-node minimization | NP-complete | Same incomplete-table semantics, different computational model/objective |
| Promise domain given succinctly | Defined by a separate predicate/algorithm | Depends on predicate encoding | Must be specified | No transfer asserted here | Not interchangeable with explicit list or full table |

## Frontier and actionable conclusions

1. Keep separate theorem labels for **complete-table FPT**, **explicit ternary-table hardness**, and **sparse-example hardness**. Record whether the number of labels (R) is polynomial in arity or the input gives all (2^m) rows.
2. The local zero-sharing theorem is potentially stronger in its parameter endpoint and model restriction than general Partial-MCSP hardness, but its proof must be checked independently for: exact hitting-number argument, mandatory input support, connectedness/read-once implication at (M-1) gates, and both directions of the two-coloring correspondence. The external paper provides context, not a correctness certificate for those details.
3. Do not claim that sparse partial hardness refutes an FPT algorithm with full-table input length (L=2^m); a sparse instance may be exponentially smaller than (L). Conversely, an algorithm polynomial in (L) is not polynomial in sparse input length.
4. Search-to-decision for Partial-MCSP is available in the CCC 2020 framework. A local constructive solver might use a similar gate-peeling/self-reduction path to extract witnesses after feasibility decisions, but gate basis, monotonicity, and the threshold model must be re-proved locally.
5. Ilango’s reverse gate elimination is a transferable proof technique: if all optimum completions have a forced gate structure, eliminate that gate under a restriction and recover a canonical core. It may help analyze low-excess layers or prove that a partial-label construction cannot be completed below a threshold. It does not alone produce a parameterized algorithm or a reduction to complete-table synthesis.
6. A future bridge from sparse labels to total tables must explicitly bound the arity blowup and prove a size-preserving completion transform. Ilango’s fixed-depth formula lifting and the local complete-frontier theorem do not give such a bridge for arbitrary shared circuit DAGs.

## Review boundaries and classifications

- The local complete-frontier result and partial monotone reduction are **internal mathematical claims**; this literature audit does not upgrade their proof grade.
- Ilango FOCS 2020 and Kristensen–Miltersen ECCC TR06-004 are established external theorem claims with reviewed primary definitions and theorem sections; Ilango’s partial-table time lower bound assumes ETH.
- Ilango–Loff–Oliveira CCC 2020 is a published conference paper. Its Partial-MCSP input definition and exact reduction were reviewed in full; its deterministic NP-hardness conclusion is presented with the paper’s cited learning-theory ancestry, and the model is general AND/OR/NOT circuit minimization on listed examples.
- Pitt–Valiant is cited only as learning-theory antecedent and source of the idea adapted locally, not as a direct circuit minimization result.
- No equivalent theorem was identified for the local monotone partial-label problem with all inputs forced, exact κ supplied, and sharing allowance fixed at zero. This is a precise no-match finding within the sources reviewed, not an originality claim.
