# Communication-matrix decompositions and certificate-port bounds

**Reviewed:** 2026-12-01. **Scope:** deterministic and randomized communication, rectangle partitions/covers, signed and nonnegative factorizations, fractional biclique parameters, and circuit size/depth transfer. This is a focused follow-up to `certificates-communication.md`; it supplies the parameter translation and warns against invalid communication-to-size inferences.

## Exact local object

The repository notes define, for a fixed monotone region primary set S and compatible projected certificate families, the residual 0/1 matrix
\[
D_{A,B}=1-|A\cap B|.
\]
The full local assumptions and derivation are in `sat-search/NOTES_PORT_CERTIFICATES.md`, “Proof and scope”: the function is complete and monotone, rows/columns derive from global minterms/minimal zero certificates, compatibility excludes overlap ≥2, and each port occurrence induces a rectangle; those rectangles partition the 1-cells of D. This is a partition of the residual matrix’s support, not merely a cover. The local partial-label and NOT-enabled settings are explicitly excluded. The global conversion also needs the note’s region/excess identity; a lower bound for one D alone is only a port-occurrence lower bound.

Write `bp_1(D)` for the minimum number of all-one rectangles that partition the 1-cells, `bc_1(D)` for the minimum all-one rectangle cover, and `bp^*_1(D),bc^*_1(D)` for the standard LP relaxations (partition constraints sum to 1; cover constraints sum to at least 1). Then every actual local implementation with p port occurrences gives
\[
p\ge bp_1(D)\ge bc_1(D),\qquad p\ge bp^*_1(D)\ge bc^*_1(D).
\]
These hold because the port rectangles are an integral exact partition, a feasible integral cover, and feasible points for both fractional LPs. The order between *integral* cover and fractional partition is not asserted here; compare only inequalities proved by feasibility.

## Matrix ranks and what each means

For a binary matrix A:

- **Real/field rank:** any partition of its 1-cells into p rectangles expresses A as a sum of p rank-one rectangle indicators over any field. Hence `rank_F(A) ≤ bp_1(A) ≤ p` for every field F. This is the repository’s direct rank theorem. Exact rational rank is preferable to floating-point SVD for small D. For integer 0/1 A, `rank_Fp(A)≤rank_Q(A)` because a nonzero minor modulo p is a nonzero integer determinant; modular ranks are useful cheap certificates but cannot exceed rational rank.
- **Binary rank (ordinary arithmetic):** `rank_01(A)=min{k:A=UV, U,V binary, UV=A over integers}`. Each product term is a rectangle and no 1-cell can occur twice, so this is exactly `bp_1(A)`, the biclique partition number. This is the exact decomposition parameter of the local port argument.
- **Boolean rank:** `rank_B(A)=min{k:A=U\odot V}` over Boolean OR/AND. This is `bc_1(A)`; overlaps between rectangles are allowed. Therefore it is a valid, possibly weaker lower bound on p, but Boolean rank must not be mistaken for the exact port partition number.
- **Nonnegative rank:** `rank_+(A)` allows arbitrary nonnegative real rank-one summands adding exactly to A. A port partition is such a factorization, so `rank_+(D)≤p`; consequently any proved lower bound on `rank_+(D)` is a valid port lower bound. It lies between real rank and binary partition number: `rank_R(D)≤rank_+(D)≤bp_1(D)`. A nonnegative rank-one summand supported on a rectangle cannot put positive mass on a zero of D, and exact summands add to each 1-cell. It may improve on real rank; it cannot improve on the exact partition optimum.
- **Signed real decompositions:** if D is expressed as a sum of q signed rank-one matrices with cancellation, then `rank_R(D)≤q`. The individual summands need not be supported on all-one rectangles and need not represent port occurrences. Thus signed-decomposition length is not an independent port measure; only the resulting ordinary rank inequality transfers.
- **Sign-rank:** for the sign matrix `2D−J`, a p-rectangle partition yields `2D−J=2Σ_i R_i−J`, so `signrank(2D−J)≤rank(2D−J)≤p+1`, hence `p≥signrank(2D−J)−1`. This is valid but dominated by `rank_R(D)≤p`, since `rank(2D−J)≤rank(D)+1`; it is not the same as the rank of D.

The [Luna signed-matrix follow-up](../reviews/signed-matrix-decomposition-luna-followup.md) checked the adjacent communication literature directly: Paturi–Simon Theorem 3 characterizes unbounded-error communication by sign-rank, while Razborov–Sherstov and Bun–Thaler lower-bound sign-rank for specified AC⁰ communication matrices. Those matrices and Alice/Bob input splits do not supply the local port partition. Even for the local completion `2D−J`, sign-rank gives at most the same real-rank lower bound on `D`, with the `+1` offset shown above; it cannot establish partition coverage, regional aggregation, or the global `3e−1` claim.

Ghosal–Karrenbauer (SEA 2025, §2, equations (2)–(5)) explicitly distinguishes real, nonnegative, binary, Boolean and fractional ranks. In particular their binary rank uses ordinary integer multiplication and equals a biclique **partition**, while Boolean rank is a biclique **cover**. Watts (2006, §§2–3) gives the graph-LP definitions and shows the fractional cover/partition are lower bounds on their integral counterparts; her example also shows fractional cover can strengthen the largest isolated-ones/fooling-set lower bound. For D, both fractional LP optima are immediate valid port lower bounds. The fractional partition LP is the relaxation of the integral partition problem; its cell constraints are equalities. The cover LP permits overlap and at least-one coverage. The LP dual gives useful weighted-cell certificates, with each candidate rectangle’s total dual weight constrained appropriately. Do not assume either LP dominates a chosen field rank on every instance.

The local notes themselves provide strict separations: a 4×4 cycle has rank 3 and partition number 4, and a 6×6 example has rank and maximum fooling clique 5 but exact partition number 6 (`NOTES_PORT_CERTIFICATES.md`, implementation/validation discussion). Thus exact partition can strengthen rank and fooling-set bounds even on small residuals. The “guarded rank-tight family” in `NOTES_COMPLETE_FRONTIER.md` reports a GF(2) minor of rank `3e−1` with matching `7e`-gate construction; this caps improvements that rely only on that selected minor, not stronger partition/LP/provider constraints elsewhere. These local claims are compared as repository evidence, not independently reverified here.

## Rectangle-cover rank lemma: comparison with Lokam

Lokam's survey states the general rank method in Section 6.2.1: for a rectangle cover `C` of `P×Q`, let `α(C)` be the minimum size of a disjoint cover embedded in `C`. For any field matrix `A` indexed by `P×Q`, Lemma 6.7 gives
`α(C) ≥ rank(A) / max_{R∈C} rank(A_R)`; if every `A_R` has constant nonzero entries, then `α(C)≥rank(A)`. The proof decomposes `A` over a minimum disjoint refinement and applies rank subadditivity. Theorem 6.9 transfers canonical rectangle-cover complexity to general and monotone **formula** size; Lemma 7.3 gives the analogous rank method for span-program cover complexity (printed pp. 120–122, 137; [full text](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf), [DOI](https://doi.org/10.1561/0400000011)).

This is adjacent context for, but does not provide, our local circuit-induced port partition: our proof direction is `rank(D)≤p` because port occurrences partition the residual matrix's 1-cells. Lokam's lower-bound lemma can use such a partition only after it is supplied. Neither the formula result nor the span-program result gives the global `rank(H)≤3e−1` DAG-excess bound or the guarded sharpness construction. The formula theorem cannot transfer to shared DAGs without an explicit reduction. See the [independent equivalence audit](../reviews/certificate-sharpness-equivalence-luna-followup.md) for source-level detail.

## Communication parameters: valid and invalid transfer

For the 1-input nondeterministic communication problem on D, a protocol is a cover of the 1-entries by accepting rectangles. Thus `N^1(D)=ceil(log_2 bc_1(D))` under the usual certificate-bit convention, and `p≥bc_1(D)≥2^{N^1(D)}`. Any lower bound on the cover number, such as a fooling set/clique, is therefore a valid port lower bound; the local matrix argument already uses this logic directly.

A deterministic protocol partitions inputs into transcript rectangles, so a protocol of c bits has at most `2^c` transcript rectangles (and accepting 1-leaves partition the 1-inputs). Consequently `bp_1(D)≤2^{CC(D)}`. This is an **upper** bound on partition number from protocol depth. A lower bound on deterministic communication complexity does not yield a lower bound on p. In particular Nisan–Wigderson’s rank/communication comparisons concern communication cost versus matrix rank and do not turn a large CC lower bound into a circuit-size or port lower bound. The local p-rectangle partition need not be a protocol tree partition with bounded depth.

For randomized communication, distinguish the error model, private/shared randomness, and matrix approximation convention. Lalonde–Mande–de Wolf (FSTTCS 2023, Theorem 1, quoting Krause) state `R^pri_ε(F) ≥ log rk^+_ε(M_F)` for Boolean communication matrices, where approximate nonnegative rank minimizes nonnegative rank over nonnegative matrices within entrywise ε. This does not directly improve a port bound: exact `D` only guarantees `rk_+(D)≤p`, while approximate rank is a minimization over nearby matrices and can be smaller than exact rank. The transfer `p≥rk^+_ε(D)` is valid only if a theorem or a direct argument proves the port partition also constrains every admissible ε-approximation; it does not. In the usual direction, exact D itself is an allowed approximation, so `rk^+_ε(D)≤rk_+(D)≤p`, which is valid but cannot be stronger than exact nonnegative rank. Kol–Moran–Shpilka–Yehudayoff (ECCC TR14-046 / ICALP 2014, Theorem 5) show the logarithm of approximate nonnegative rank is equivalent up to constants/additive terms to a smooth rectangle bound. That is a randomized-communication characterization/lower-bound framework, not a new exact port partition theorem.

Faenza–Fiorini–Grappe–Tiwary (arXiv:1105.4127 v2; journal 2015) relate log nonnegative rank to randomized protocols computing a nonnegative matrix **in expectation**. Their model is a matrix-valued protocol and their motivating objects are slack matrices of polytopes. The theorem does not identify circuit gate count or local port count with randomized communication. If applied to D, the only immediate port transfer remains the exact nonnegative-rank inequality above.

### ε-sensitive nonnegative rank gives general Boolean circuit lower bounds

Hrubeš, “On ε-Sensitive Monotone Computations,” ECCC TR19-034 Rev. 1 (2020), §§2.2–3, defines a different matrix (M(f)): rows are rejecting inputs, columns accepting inputs, and each positive entry is their Hamming distance. For (R(f)=\min_{\epsilon>0}\operatorname{rank}_+(M(f)-\epsilon J)), Theorem 3 gives (R(f)=O(C(f)+n)), and some non-explicit (n)-variable functions have (R(f)\ge2^{\Omega(n)}). Theorem 4 identifies (R(f)) within an additive (2n+1) of the minimum inequality count of a polyhedron separating accepting from rejecting inputs. The full-text proof route uses slack-matrix/extension-complexity facts; see [the signed-rank second-pass review](../reviews/signed-rank-second-pass.md) for theorem references and scope.

This is direct circuit-size prior art for an ε-sensitive **nonnegative rank**, but it is not a rank theorem for the local port matrix. Hrubeš's (M(f)) is strictly positive, so subtracting εJ can preserve nonnegativity; the local (D\in\{0,1\}^{A\times B}) has zeros, so (D-\epsilon J) is generally negative. Further, (M(f)) ranges over all accepting/rejecting strings, whereas D uses compatible regional certificate projections. No source reviewed here maps (R(f)) to local port count or excess.

## Circuit size versus depth; formula caveat

Karchmer–Wigderson (1990, §2, Theorem 2.2) identify monotone circuit depth with deterministic communication complexity of the monotone minterm/maxterm search relation: the parties find a common variable. Sokolov's dag-like Boolean communication game (CSR 2017, Theorem 3.2) separately characterizes Boolean circuit size up to constant factors; for his monotone MonBit game, size agrees with monotone circuit size. Garg–Göös–Kamath–Sokolov (STOC 2018) give the related monotone rectangle-DAG characterization. These correct the blanket claim that KW work captures only depth, but remain generic circuit-size representations. None states the local residual D partition, port count, or global excess aggregation. The local proof must still establish those steps from its own region construction.

## Prior-art verdict and actionable uses

No reviewed source states the repository-specific theorem for the residual `D_{A,B}=1−|A∩B|` formed from regional projections, nor the DAG excess inequality. The standard decomposition theory validates multiple port lower bounds **conditional on the local port-partition lemma**; it does not independently establish that lemma or the region aggregation. No contradiction or subsumption found. Novelty remains unresolved; the negative search is not evidence of originality.

Useful next calculations for each compatible local D:
1. Compute exact rational rank, rank over several small primes, maximum fooling clique, exact rectangle partition, fractional partition LP, fractional cover LP, and nonnegative rank lower bounds. Keep the output as separate named parameters.
2. Use LP dual weights as compact checkable certificates. A dual feasible weighting proves p at least its objective; verify constraints over every all-one rectangle (or a sound rectangle-enumeration method).
3. Search hard minors for `rank_+` or LP gaps on local residual families. The guarded family’s rank equality only closes rank-only arguments on its selected minor.
4. Preserve full certificate identities for provider-aware constraints: the local notes document that duplicate regional projections can have distinct global providers. Matrix row deduplication preserves ordinary partition number but can erase eligibility information.
5. Do not import randomized-CC lower bounds, sign-rank, generic communication complexity, or polyhedral extension-complexity bounds as circuit-size claims without an explicit reduction matching inputs, matrix, approximation and circuit model.

### Status labels

- **Mathematical correctness:** inequalities above follow from exact rectangle/factorization definitions and the repository’s stated local port-partition lemma. The regional projection lemma and guarded sharpness construction have not been independently proof-audited in this follow-up.
- **Publication status:** sources below distinguish peer-reviewed publications from ECCC/arXiv versions.
- **Novelty:** established decomposition/communication mathematics; local application and sharpness novelty unresolved.
- **Review completeness:** full mathematical sections reviewed for SEA 2025, Watts 2006, KW 1990, NW 1995, KMSY 2014 and Faenza et al. 2015. FSTTCS 2023 Theorem 1 and definitions reviewed in full PDF; its cited Krause original was not separately opened. Exact local notes were read. No abstract-only item is used for a theorem claim.
# Independent rectangle-rank comparison

Lokam's survey gives the standard general form of the rank method: for a rectangle cover
`C` of `P×Q`, let `α(C)` be the minimum number of rectangles in a disjoint cover whose
members are each contained in a rectangle of `C`. For any field matrix `A` indexed by
`P×Q`, Lemma 6.7 states
`α(C) ≥ rank(A) / max_{R∈C} rank(A_R)`; if every rectangle restriction has constant
nonzero entries, then `α(C)≥rank(A)`. The proof is rank subadditivity over a minimum
disjoint refinement. Theorem 6.9 applies the canonical-cover parameter to general and
monotone **formula** size, and Lemma 7.3 gives the analogous span-program cover bound
(printed pp. 120–122, 137; [full text](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf),
[DOI](https://doi.org/10.1561/0400000011)). This contextualizes our local proof but
does not supply its circuit-induced port partition, a DAG-excess theorem, or the claimed
global `rank(H)≤3e−1` bound. The formula result cannot be transferred to shared DAGs
without a separate reduction. Full-text review and exact comparison are recorded in the
[independent certificate-equivalence audit](../reviews/certificate-sharpness-equivalence-luna-followup.md).
