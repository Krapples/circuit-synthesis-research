# Signed rank and certificate-port decompositions: Luna follow-up

**Reviewer:** Luna
**Date:** 2026-12-01
**Scope:** theorem-level comparison of sign-rank and real rank-one decompositions with the local certificate residual matrix and port partition. This is a bounded follow-up to [`signed-rank-second-pass.md`](signed-rank-second-pass.md) and [`regional-port-bound-prior-art.md`](regional-port-bound-prior-art.md). It does not re-prove the repository's projection, port-partition, excess-aggregation, or guarded sharpness claims.

## Findings

### The local object and the port theorem have different algebra

The local notes use a compatible-pair matrix `D[A,B]=1−|A∩B|∈{0,1}`. Conditional on the repository's structural lemma that each port occurrence induces an all-one rectangle and these rectangles partition the 1-entries, a partition into `p` rectangles gives

\[
D=\sum_{i=1}^{p}\mathbf 1_{X_i}\mathbf 1_{Y_i}^{\mathsf T},\qquad
\operatorname{rank}_{\mathbb F}(D)\le p
\]

over every field. This rank inequality is a consequence of an **exact disjoint rectangle-indicator sum**. It is the correct interface from a residual matrix to ports. A sum of signed rank-one matrices, a sign representation, or a communication protocol is not itself such a port allocation: summands may have arbitrary real entries, support zeros of (D), and cancel.

For the completed sign matrix `S=2D−J`, with `0↦−1` and `1↦+1`, `S` has no zero entries, so sign-rank is defined. The exact inequalities

\[
\operatorname{sr}(S)\le \operatorname{rank}_{\mathbb R}(S)
\le \operatorname{rank}_{\mathbb R}(D)+1\le p+1
\]

hold whenever the port partition exists. Therefore a lower bound on `sr(S)` can imply `p≥sr(S)−1`, but it cannot exceed what a lower bound on the same ordinary real rank can prove. A known sign-rank lower bound applies only when the exact row/column index sets and sign pattern match its theorem; no reviewed theorem identifies this `S` with the matrix of the cited AC⁰ examples or transfers their asymptotics to circuit excess. Zero entries in `D` must not be left implicit: sign-rank applies to `S`, not to a matrix with zeros.

Likewise, if `D=Σᵢ₌₁ᵠ uᵢvᵢᵀ` with arbitrary real vectors, then `q≥rank_R(D)`; this is ordinary rank factorization and does not say that each outer product is an all-one rectangle indicator. Nonnegative rank, Boolean rank, binary rank, fractional cover and partition LPs remain separate parameters with the definitions and inequalities in the existing signed-rank review. No one of them supplies the local port-partition lemma or the sum of regional costs into `e=B−m+1`.

### Paturi–Simon: sign-rank characterizes UPP communication, not port count

Ramamohan Paturi and Janos Simon, “Probabilistic Communication Complexity,” *Journal of Computer and System Sciences* 33(1), 106–123 (August 1986), DOI [10.1016/0022-0000(86)90046-2](https://doi.org/10.1016/0022-0000(86)90046-2). An earlier version was presented at FOCS 1984. The full author-posted journal text was read, including §5, Theorem 3, pp. 113–114, and the sign-preserving approximation definition immediately preceding it.

For Boolean communication matrix `F[x,y]=f(x,y)`, call `F̂` an approximation when `F̂[x,y]>0` on 1-entries and `<0` on 0-entries. Theorem 3 says if `d` is the least number of real rank-one matrices summing to such a sign-consistent approximation, then the unbounded-error probabilistic communication complexity `C̃_f` satisfies

\[
\lceil\log_2 d\rceil\le\widetilde C_f\le\lceil\log_2 d\rceil+1.
\]

Thus `d` is sign-rank of the associated `{-1,+1}` communication matrix. This is a theorem about two-party communication with arbitrarily small positive bias, not formula size, monotone circuit size, arbitrary circuit gate count, or local port number. Its rank-one factors are real-valued and can use cancellation; they are not monochromatic rectangles.

### Razborov–Sherstov and Bun–Thaler: strong sign-rank lower bounds under an unrelated input split

Alexander A. Razborov and Alexander A. Sherstov, “The Sign-Rank of AC$^0$,” *SIAM Journal on Computing* 39(5), 1833–1855 (2010), DOI [10.1137/080744037](https://doi.org/10.1137/080744037); preliminary FOCS 2008, pp. 57–66. Full author-posted journal text was read at least through the definition, Theorem 1.1 and its communication interpretation (§1.1). For

\[
f_m(x,y)=\bigwedge_{i=1}^{m}\bigvee_{j=1}^{m^2}(x_{ij}\wedge y_{ij}),
\]

Theorem 1.1 proves the communication matrix `[f_m(x,y)]_{x,y}` has sign-rank `2^{Ω(m)}`. Their corollary gives `U(f_m)=Ω(m)`. The theorem studies a specific AC⁰ function split into two parties' input blocks. It does not state a monotone minterm/maxterm certificate theorem or a local decomposition of a circuit into regions and ports.

Mark Bun and Justin Thaler, “Improved Bounds on the Sign-Rank of AC⁰,” in *43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016)*, LIPIcs 55, Article 37, pp. 37:1–37:14, DOI [10.4230/LIPIcs.ICALP.2016.37](https://doi.org/10.4230/LIPIcs.ICALP.2016.37), publication date 2016-08-23. The published 14-page open-access paper was reviewed at theorem/conclusion level. It generalizes the Razborov–Sherstov construction and reports a sign-rank lower bound `exp(Ω̃(n^{2/5}))` for a function in AC⁰, improving their `exp(Ω(n^{1/3}))` dependence. This strengthens the sign-rank result in that communication/circuit setting; it still does not address `D[A,B]`, port partitions, or DAG excess.

## Comparison with the repository claims

| Local claim | What these signed-rank sources establish | Relation / unresolved obligation |
|---|---|---|
| One region's port lower bound | Paturi–Simon characterizes UPP communication by sign-rank; Razborov–Sherstov and Bun–Thaler prove sign-rank lower bounds for specified communication matrices. | Complement `D` to `S=2D−J` if using sign-rank. The only immediate route is `sr(S)−1≤rank(D)≤p`; ordinary rank on `D` already upper-bounds this witness. No source constructs the required port rectangles. |
| Global `rank(H)≤3e−1` | No reviewed signed-rank theorem relates a selected certificate matrix to total DAG excess. | Not subsumed or contradicted; regional aggregation and the global excess proof remain local obligations. |
| Regional certificate decomposition | The papers use a fixed communication input partition, not primary-variable projections of global minterms/maxterms through repeated DAG wires. | No matching projection/interface theorem was found. Need prove compatibility, port rectangle coverage/disjointness, then sum regional costs. |
| Guarded rank-tight construction | No cited sign-rank result studies the `6e+1`-input, `7e`-gate guarded family or its `3e−1`-rank minor. | No contradiction and no novelty conclusion. Existing finite checks remain computational repository evidence; symbolic all-`e` proof and equivalent-terminology search remain open. |

## Actionable use and limits

1. If the goal is the existing port lower bound, prioritize direct rank over several fields and exact binary-rank/rectangle-partition lower bounds. The latter preserve the combinatorial meaning of a port. Signed rank can be a supplemental certificate only after encoding `D`'s zeros as signs and keeping the `+1` rank offset in `S=2D−J`.
2. A sign-rank lower bound on `S` is at best a lower bound on `rank_R(D)+1`; it cannot outrun the actual real rank of the same `D`. It may still offer a different proof certificate for that rank lower bound, but no efficiency or strength improvement for the repository's matrices is established here.
3. Do not turn Paturi–Simon `log sr(M)` into a port count: it is a UPP communication measure for a chosen two-party function. KW deterministic protocols, nondeterministic rectangle covers, UPP sign-rank and circuit gates have different costs and transfer directions.
4. To test the exact local construction, compute $\operatorname{sr}(2D-J)$ only as an auxiliary matrix statistic, alongside ordinary rank and exact rectangle partition. Report row/column restrictions and signs explicitly; it cannot validate the projection-to-port proof or all-(e) sharpness.

## Classifications

- **Mathematical correctness:** the Paturi–Simon characterization and AC⁰ sign-rank theorems were read in source; the elementary inequalities `sr(2D−J)≤rank_R(2D−J)≤rank_R(D)+1≤p+1` follow by subadditivity and the conditional port partition. This review does not independently audit local certificate claims.
- **Publication status:** Paturi–Simon is a peer-reviewed JCSS article with FOCS 1984 preliminary version; Razborov–Sherstov is a peer-reviewed SIAM J. Comput. article with FOCS 2008 preliminary version; Bun–Thaler is a peer-reviewed ICALP 2016 LIPIcs article.
- **Novelty:** signed-rank versus port-accounting distinction is a model comparison. No exact equivalent or contradiction was found in these sources; this bounded search is not evidence of originality for any local theorem.

## Search and review boundary

Search terms included “signed rectangle partition,” “signed rank-one decomposition,” “sign-rank rectangle cover,” “threshold cover communication,” “Paturi Simon sign-rank,” “monotone circuit certificate rank,” and local intersection/port variants. Citation trails followed Paturi–Simon through Razborov–Sherstov and Bun–Thaler and checked references in the existing signed-rank and regional-port audits. Full mathematical text was reviewed for Paturi–Simon and Razborov–Sherstov; Bun–Thaler's published primary page, metadata, abstract and theorem conclusion were reviewed, but not every proof step. Existing local rank and certificate evidence was inherited from the cited repository reviews, not rechecked in full here. No claim of exhaustive literature coverage is made.
