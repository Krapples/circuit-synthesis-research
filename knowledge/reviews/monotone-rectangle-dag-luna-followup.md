# Luna follow-up: monotone Karchmer–Wigderson rectangle-DAGs

**Review date:** 2026-12-01. **Scope:** focused primary-text audit of monotone KW DAG / rectangle-DAG characterizations and later lifting applications, compared with the local certificate-port residual matrix. This supplements [`rank-tight-family-equivalence-audit.md`](rank-tight-family-equivalence-audit.md), which already reviewed Sokolov Theorem 3.2 and the generic rectangle-DAG equivalence. This pass does not re-prove the local result or claim exhaustive coverage.

## Local target and model

Repository model: a complete monotone Boolean function computed by a binary AND/OR DAG. Write `m` for essential inputs, `B` for gates, and `e=B−m+1` for excess. Cutting repeated wires creates read-once formula regions with primary leaves and incoming port leaves. In a region of primary support `S`, selected global minterms and minimal zero certificates project to sets `A,B⊆S`; compatible pairs have `|A∩B|≤1`, and

`D[A,B] = 1−|A∩B|`.

The local argument claims that each incoming port occurrence gives an all-one rectangle and that these rectangles partition the 1-cells of `D`; hence `rank_F(D)≤p` for every field, where `p` counts these port occurrences. The global claim separately asserts `rank(H)≤3e−1` for `H[S,T]=|S∩T|−1`; its proposed guarded family has `6e+1` essential inputs, `7e` binary gates, and a selected GF(2) minor of rank `3e−1`. The local source notes contain the exact projection, proof, model exclusions and reported finite evidence: [`NOTES_PORT_CERTIFICATES.md`](../../sat-search/NOTES_PORT_CERTIFICATES.md), [`NOTES_COMPLETE_FRONTIER.md`](../../sat-search/NOTES_COMPLETE_FRONTIER.md). These internal claims are comparison targets, not independently verified by this literature pass.

## Established KW DAG theorem: size equivalence, not a matrix-rank theorem

Dmitry Sokolov, “Dag-like Communication and Its Applications,” ECCC TR16-202 (2016; Rev. 1 accepted 2017-05-03), published in *Computer Science—Theory and Applications*, CSR 2017, LNCS 10304, pp. 294–307, DOI [10.1007/978-3-319-58747-9_26](https://doi.org/10.1007/978-3-319-58747-9_26). The ECCC full text gives the source definitions and Theorem 3.2 (PDF §§2–3, pp. 3–9; exact theorem on p. 8).

For disjoint assignment sets `U,V⊆{0,1}^n`, `Bit` asks for a coordinate where Alice's and Bob's bits differ; `MonBit` asks for `i` with `x_i=1,y_i=0`. Sokolov's Boolean communication game is a finite DAG of size equal to its node count, with out-degree at most two and a Boolean predicate at each node defining the valid input-pair rectangle; a valid pair at an internal node remains valid at at least one child, and each valid leaf is labeled by a correct answer (Definition 2.1, pp. 3–4; Remark 2.1 explains the rectangle view).

**Theorem 3.2.** A Boolean communication game DAG for `Bit_f` of size `S` exists iff a Boolean circuit for `f` of size `O(S)` exists. For monotone `MonBit_f`, a game of size `S` exists iff a monotone circuit for `f` has size `S` (p. 8). The monotone proof uses the same AND/OR circuit structure and needs no negation; the nonmonotone construction permits NOT and states only a constant-factor relation. The theorem is peer-reviewed circuit-size prior art: monotone KW DAGs are a size characterization, not merely the classical tree protocol's depth/formula characterization.

This is the right general model comparison, but it gives **no** certificate projection, `D` matrix, port-occurrence partition, or `e=B−m+1` relation. Nor does it state the universal `rank(H)≤3e−1` bound or the guarded family. Its DAG node count is circuit size in the characterized model; the local `p` is a count of selected incoming occurrences in one cut region. Equating these measures requires a separate reduction.

## Forward development: lifting lower bounds for rectangle-DAGs

**Garg–Göös–Kamath–Sokolov (2020).** Ankit Garg, Mika Göös, Pritish Kamath and Dmitry Sokolov, “Monotone Circuit Lower Bounds from Resolution,” *Theory of Computing* 16(13), Article 13, pp. 1–30 (published 2020-11-09; received 2018-07-26; revised 2020-09-26), DOI [10.4086/toc.2020.v016a013](https://doi.org/10.4086/toc.2020.v016a013); extended abstract appeared at STOC 2018. Full text reviewed at §§1–3, especially rectangle-DAG definition and Theorem 1 (journal pp. 2–4; primary [PDF](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf)).

They define an `F`-DAG solving a total search relation by feasible sets at nodes, root feasible everywhere, each internal node's feasible set covered by its two children, and each leaf's feasible set contained in the set of inputs for its labeled valid output. A rectangle-DAG specializes `F` to indicator functions of rectangles. For monotone KW, each input is a pair `(x,y)∈f⁻¹(1)×f⁻¹(0)` and a valid answer is `i` with `x_i>y_i`. The monotone circuit complexity of `f` equals the minimum rectangle-DAG size solving this relation (journal §2.2, p. 3; recalled in §1, p. 2).

Their main Theorem 1 proves a lifting bound: for an arbitrary search problem `S⊆{0,1}^n×O` and a sufficiently large polynomial-size index gadget `IND_m`, `rect-dag(S∘IND_m^n)=n^{Θ(w(S))}`, with the theorem's parameter `m=n^δ` for a sufficiently large constant `δ` (journal §3, pp. 4–5). The proof extracts a width-`O(d)` conjunction-DAG from a rectangle-DAG of size `n^d`. This is a strong algorithm for proving monotone circuit lower bounds from query/Resolution width. It studies the minimum size of a protocol DAG for a search relation; it does not derive the local projected residual matrix or its port partition.

**de Rezende–Vinyals (2025).** Susanna F. de Rezende and Marc Vinyals, “Lifting with Colourful Sunflowers,” 40th Computational Complexity Conference (CCC 2025), LIPIcs 339, Article 36, pp. 36:1–36:19, published 2025-07-29, DOI [10.4230/LIPIcs.CCC.2025.36](https://doi.org/10.4230/LIPIcs.CCC.2025.36). The published full text was reviewed at the DAG/rectangle-DAG definitions and lifting theorem (Theorem 11, PDF pp. 5–6) and its circuit applications (pp. 3–4, 13–14).

They define a DAG-like communication protocol as a DAG whose nodes hold subsets of the two-party input space, whose internal node set is covered by its children, and whose leaves carry answers valid throughout that node. A rectangle-DAG requires each node set to be a combinatorial rectangle; triangle-DAGs allow combinatorial triangles (p. 6). Their Theorem 11 states that, for a relation `S:Σ^n→Z`, the size of any triangle-DAG solving `S∘IND_m^n` is at least `(m/(A·|Σ|·w(S)·log(mn)))^{w(S)}` for an absolute constant `A`; rectangle-DAGs inherit this bound because they are a special case. The article explicitly identifies monotone circuit size with `mKW` rectangle-DAG size, and monotone-real circuit size with triangle-DAG size (p. 10). Colorful-sunflower lifting yields new monotone circuit and proof lower bounds; this extends the DAG-size lifting toolbox, with parameters tied to index gadgets, subcube-DAG width and the composed search relation.

Again, this is prior art about lower-bounding **the size of a DAG protocol for mKW or a composed search problem**. It does not establish the local `D` matrix, the selected-certificate/port labeling, or any rank-to-excess inequality. The paper also explicitly separates monotone Boolean rectangles from monotone-real triangles; these models must not be merged in a local comparison.

## Exact comparison with the local port proof

| Object | Inputs / outputs | Quantity bounded | What it does not provide |
|---|---|---|---|
| Standard `mKW(f)` | All opposite-value assignments (or, monotonically, minterm/maxterm certificates); output any coordinate in `x∩y` | Minimum rectangle-DAG size equals monotone AND/OR circuit size | No rank of the local projected matrix and no excess accounting |
| Local region matrix `D` | Selected global minterms/zero certificates after projection to one region; compatible intersections at most one; `D=1−|A∩B|`; the unique full-certificate intersection is assigned to an incoming port | A specified set of port-occurrence rectangles partitions the 1-cells, so `rank_F(D)≤p` and stronger partition bounds may apply | No full-circuit mKW protocol theorem automatically converts `p` to `e` or bounds global `rank(H)` |

There is a close search-relation connection: for a compatible pair with `D[A,B]=1`, the unique certificate-intersection coordinate lies outside the region's primary leaves, hence at a port. But an `mKW` size theorem alone does not prove that the selected pair set and designated port answers induce those exact port rectangles. That structural mapping is the local lemma. Even after it is proved, summing regional `p` values and relating them to `e`, or establishing the global `3e−1` bound and guarded witness, are separate arguments.

The local rank inequality is in the opposite direction from the usual use of KW/DAG lower bounds: the known DAG characterizations say a *small circuit gives a small protocol DAG*, whereas the local cut directly expresses `D` as a sum/partition of port rectangle indicators and concludes `rank(D)≤p`. Lokam's rectangle-cover rank lemma (already registered in the [certificate equivalence follow-up](certificate-sharpness-equivalence-luna-followup.md)) is the generic linear-algebraic context; it too presupposes a cover/refinement. Neither source supplies the local cover construction.

## Research status and actionable obligation

| Claim | Literature relation | Status |
|---|---|---|
| General monotone KW-DAG / rectangle-DAG characterization of monotone circuit size | Established exact-size correspondence (Sokolov; independently restated in later lifting work) | Published, full-text reviewed |
| Local `rank(D)≤p` from certificate projection and port occurrences | Compatible with rectangle-DAG/rectangle partition language, but the decisive projected pair map and port partition are repository-specific | Local proof obligation; literature does not establish it automatically |
| Global `rank(H)≤3e−1` and guarded all-`e` family | No equivalent theorem or construction identified in these sources | Bounded no-match only; no originality claim, no proof verification |

**Action:** keep the local proof as a certificate-pair-to-port rectangle partition. If pursuing a reduction to mKW, state the chosen row/column subsets, their assignment/certificate encodings, designated outputs, and a size/excess-preserving map. A protocol-DAG characterization may then support an independent encoding or lower-bound route, but currently gives no replacement for the local rank proof or global excess aggregation.

**Search/review limit:** exact-title and citation searches targeted Karchmer–Wigderson, Razborov/Krajíček DAG-like games, Sokolov and its later rectangle-DAG lifting uses, biclique partition and read-once branching-program terminology. This pass fully reviewed Sokolov's ECCC theorem/model, the relevant GGKS 2020 article sections and the relevant CCC 2025 theorem text. The local repository already contains broader Pudlák/Gál–Pudlák and biclique partition audits; they were cross-checked, not repeated. No broad new survey of every monotone branching-program model was completed; model-equivalence searches beyond these sources remain open.
