# Monotone circuits, formula readability, and read-k circuits

*Bounded source review · 2026-12-01 · source and theorem details in the sidecar JSONL.*

## Definitions that must not be conflated

- A **monotone circuit** is a DAG with AND/OR gates only; its size is usually the number of gates. Sharing is allowed, and unbounded fan-out is conventional unless stated otherwise.
- A **monotone formula** is a tree over AND/OR. Its **read-k/readability** parameter counts occurrences of each variable at leaves, not the number of consumers of a shared DAG signal. Formula size is usually leaf count; it is not a gate count unless the fan-in and tree conventions make the conversion explicit.
- Stasys Jukna's **semantic read-k monotone circuit** is a specific algebraic-shadow parameter: replace OR/AND by +/× to form a formal polynomial. Each prime implicant of the computed monotone function must have a shadow monomial whose support is that implicant and whose individual variable degrees are at most k. This is neither fan-out nor ordinary formula readability. A syntactically read-k variant bounds every polynomial monomial and is stronger.
- The repository's repeated-port accounting cuts a DAG at repeated wires and counts each receiving occurrence separately. Its gate-elimination/excess parameter is a structural DAG-sharing measure. A high-fan-out signal may create many port occurrences, but that does not make the resulting circuit Jukna-read-k, nor does a read-k formula parameter equal excess.

These distinctions determine applicability. Read-once tree theorems can describe the zero-sharing endpoint after a proved normalization to a formula/cotree. Bounded-occurrence formula hardness and semantic read-k circuit comparisons do not directly prove the repository's certificate-port bound.

## Classical monotone lower bounds

Razborov's approximation method and Alon–Boppana's strengthening provide landmark lower bounds for explicit monotone functions. Alon and Boppana, “The Monotone Circuit Complexity of Boolean Functions,” *Combinatorica* 7(1), 1–22 (March 1987), DOI [10.1007/BF02579196](https://doi.org/10.1007/BF02579196). **Full text reviewed**, including their Theorem statements and argument overview (pp. 1–5), plus later applications.

Let (mathrm{CLIQUE}(m,s)) be a Boolean function on the ({m\choose2}) graph-edge variables, equal to 1 iff the graph has an s-clique. Their main bound (p. 2) is

\[
L^+(\mathrm{CLIQUE}(m,s))\ge \frac18\left(\frac{m}{4s^{3/2}\log m}\right)^{(\sqrt{s}+1)/2}.
\]

For (s=\lfloor(m/(8\log m))^{2/3}\rfloor), this yields
\(L^+(\mathrm{CLIQUE}(m,s))=\exp(\Omega((m/\log m)^{1/3}))\). For fixed s, they also prove (L^+(\mathrm{CLIQUE}(m,s))=\Omega(m^s/(\log m)^s)) and that any monotone circuit computing it contains at least that order of AND gates (p. 2). The proof adapts Razborov's approximation method: represent intermediate monotone functions by a restricted approximation lattice and show an accepting clique input would force acceptance on a random complete (s−1)-partite graph, contradicting correctness (Sections 2–3). Bounds depend on the exact clique promise/function and monotone basis; they do not imply comparable lower bounds for circuits with NOT gates or for arbitrary monotone targets.

Later work strengthens and extends this toolkit. Robust-sunflower arguments give monotone lower bounds for matching and clique-approximation variants; see the source trail through Cavalar–Kumar–Rossman (Algorithmica 84 (2022), DOI 10.1007/s00453-022-01000-3), Błasiok–Meierhöfer (CCC 2025, DOI 10.4230/LIPIcs.CCC.2025.4), and Cavalar et al. (STOC 2026, DOI 10.1145/3798129.3800824). The Kardeş ECCC report reviewed below supplies a current bridge from monotone lower bounds to circuits with limited NOT gates, but remains a distinct negation-count theorem.

## Read-once and bounded-occurrence monotone formulae

Gurvich's 1977 characterization, with an alternative proof by Karchmer, Linial, Newman, Saks and Wigderson, is directly certificate-shaped. “Combinatorial Characterization of Read-Once Formulae,” *Discrete Mathematics* 114(1–3), 275–282 (1993), DOI [10.1016/0012-365X(93)90372-Z](https://doi.org/10.1016/0012-365X(93)90372-Z). **Full text reviewed:** definitions and Theorems 1.1 and 2.6 (journal pp. 275–279; author manuscript pagination differs).

For a monotone Boolean function depending on every variable, read-once formulae are exactly the minimum-leaf formulae (n variable leaves). Theorem 1.1 states: (f) is read-once iff for every maxterm (T\in\mathrm{MAX}(f)) and minterm (S\in\mathrm{MIN}(f)),
\[
|S\cap T|=1.
\]
The criterion recognizes a formula/tree property from complete minimal certificate families. It is a useful zero-excess structural test, but assumes total monotone (f) and formula leaf-occurrence complexity. It does not characterize a shared monotone circuit or partial truth-table completion. Repository regional certificates use stronger contextual projections at subregions; their intersection matrix/rank theorem is not just this read-once characterization.

Elbassioni, Makino and Rauf, “On the Readability of Monotone Boolean Formulae,” *Journal of Combinatorial Optimization* 22(3), 293–304 (2011), DOI [10.1007/s10878-009-9283-0](https://doi.org/10.1007/s10878-009-9283-0). **Full text reviewed** from the author manuscript; theorem-level exact reduction details not independently rebuilt here. Read-k counts leaf occurrences in an equivalent AND/OR formula. They show NP-hardness of deciding whether a given monotone formula represents a read-twice function; their reduction also yields NP-hardness of approximating readability within (O(n)) (paper abstract/introduction). This is a recognition/representation hardness result, not hardness of minimizing a shared circuit, and it leaves open recognition from a monotone CNF/DNF normal-form input as phrased in the paper.

## Algebraic read-k monotone circuits

Jukna, “Notes on Boolean Read-k and Multilinear Circuits,” *Discrete Applied Mathematics* 360 (2025), 307–327, DOI [10.1016/j.dam.2024.09.023](https://doi.org/10.1016/j.dam.2024.09.023); preprint ECCC TR22-084 / arXiv:2207.08701 (submitted 18 July 2022). **Full text reviewed:** definitions §§3–4, Theorems 1–4, Lemma 9, and conclusion (journal version; arXiv full text).

For monotone (f), (B_k(f)) is minimum size of a monotone DAG circuit that satisfies the semantic shadow condition. Theorem 1: minimum size of a monotone constant-free arithmetic ((+,\times)) circuit computing the homogeneous multilinear polynomial (P_F=\sum_{S\in\mathcal F}c_S\prod_{i\in S}x_i), (c_S>0), equals the minimum size of a read-1 monotone Boolean circuit computing (f=\bigvee_{S\in\mathcal F}\bigwedge_{i\in S}x_i). Theorem 3 states a multilinear DeMorgan circuit computing (f) can be transformed into a no-larger monotone read-1 circuit computing its monotone closure (f^\triangledown(x)=\bigvee_{z\le x}f(z)), which equals (f) when f is monotone. Theorem 4 gives the homogeneous monotone case as equality of the minimum multilinear DeMorgan and read-1 monotone circuit sizes. Lemma 9 gives a family where read-2 monotone circuits are exponentially smaller than read-1 circuits (the separation is about the algebraic read-k parameter, not formula occurrence or graph fan-out).

Use these theorems only with the paper's shadow-polynomial definition, homogeneous assumptions where stated, and its DAG gate-size measure. They show that limiting idempotence via bounded shadow degrees can sharply change monotone-circuit size. They do not imply a fixed-port bound or a general FPT synthesis algorithm in DAG excess. A promising local use is to classify a repeated-port region by whether its certificate behavior yields low-degree shadows, then prove an explicit conversion from each port's repeated signal uses to the required monomial-degree bound; absent this lemma, the parameters stay separate.

## Comparison with the repository's repeated-port certificate bounds

The local [regional certificate port bounds](../../sat-search/NOTES_PORT_CERTIFICATES.md) decompose a complete monotone circuit at repeated wires, make a read-once tree inside each region, and count each incoming repeated-wire use as its own leaf occurrence. The proof projects global minterms and minimal zero certificates onto the fixed region primary set; each compatible positive/negative pair shares a unique tree path ending at a primary or port. The residual matrix (D_{A,B}=1-|A\cap B|) has a rectangle partition per port occurrence, giving rank/clique/exact-partition lower bounds on regional port count.

This is not a generic read-k theorem: (a) it applies to complete monotone label families, not arbitrary partial promises or NOT-enabled circuits; (b) it bounds occurrences of inter-region DAG wires, while a formula's read-k counts primary variable leaves and Jukna's read-k is a semantic algebraic witness condition; (c) its certificate projections are local to a fixed decomposition. The existing global excess relation then sums port occurrences and supports sound pruning for the repository's exact synthesis model. Classical read-once facts can simplify the (e=0) region and give a certificate intersection sanity check. For (e>0), transferring read-k results requires an explicit parameter conversion or proof, not terminology alone.

## Research directions and open points

1. Prove or refute a region lemma: if each port feeds at most k tree occurrences, does the induced local certificate family have an algebraic read-k shadow representation of size controlled by the region? Jukna's read-k is not plain port multiplicity, so this needs construction.
2. Characterize when local certificate-intersection matrices from a region have stronger lower bounds than read-once's exact-one condition. Candidate tools include blockers/clutters, rectangle partition number, Boolean rank, and robust-sunflower structure.
3. Explore completeness-sensitive boundaries: the read-once criterion and local port argument rely on all minimal minterm/maxterm certificates. Partial truth tables can invalidate an apparent certificate intersection; do not use them without a completion/coverage theorem.
4. For bounded excess, test whether repeated-port regions can be canonicalized through cograph/read-once recognition plus bounded-read recognition. Current recognition hardness at read-2 from formula input cautions against assuming a simple polynomial recognizer.
5. Cross-reference the separate [recent explicit lower-bound review](recent-explicit-lower-bounds.md): new gate-elimination methods over unrestricted (B_2) circuits and NOT-limited monotone-family lower bounds illuminate different parameters; neither substitutes for the local port theorem.

## Novelty, correctness and publication classification

*Follow-up on sensitivity bounds:* [`read-k sensitivity second pass`](../reviews/readk-bounded-occurrence-third-pass.md) records Bafna et al.'s stronger sensitivity estimates for regular constant-depth read-k formulas and read-k DNFs, alongside Huang's later universal sensitivity theorem. The old subclass theorem is retained for its stronger restricted exponents and proof methods; sensitivity conjecture status is settled for all Boolean functions. Neither result identifies read-k with circuit-DAG excess.

| Result | Correctness / scope | Publication | Relation to local work |
|---|---|---|---|
| Razborov / Alon–Boppana monotone clique lower bounds | Established monotone AND/OR circuit/formula results with stated clique input model | Published | Foundational technique, not a direct local target bound |
| Gurvich / KLNSW read-once criterion | Established complete monotone minterm/maxterm characterization for formula occurrence = 1 | Published (Gurvich earlier; KLNSW 1993 alternative proof) | Theorem-level baseline for zero-sharing; local regional port theorem is structurally distinct |
| Elbassioni–Makino–Rauf readability hardness | Published result for representation recognition and formula leaf occurrences | Published 2011 | Warns bounded-read recognition can be hard; not a shared-circuit theorem |
| Jukna algebraic read-k results | Published theorem under semantic shadow-degree definition | Published 2025; ECCC/arXiv precursor | Potential bridge to algebraic/certificate methods; no direct excess result located |
| Repository repeated-port rank theorem | Internal complete-monotone regional argument; see local notes and evidence grades | Unpublished internal research | Different local parameter from all read-k notions; do not claim subsumption absent reduction |

## Constructive readability from bounded co-occurrence width

Golumbic, Mintz and Rotics (2006, Theorem 3, p. 1476) prove that a **normal positive function given in SOP form** whose co-occurrence graph is a partial `k`-tree has an equivalent read-`2k` AND/OR formula constructible in `O(n^(k+1))` time. Their Corollary 1 extends the same bound to `k`-orderable co-occurrence graphs. The algorithm uses a bounded-degeneracy ordering and memoized clique-extension states; the read-`2k` bound counts leaf occurrences of each variable. Theorem scope, proof sketch, `k=1` case and review limits are in the [Luna follow-up](../reviews/readk-bounded-occurrence-luna-followup.md).

This is a useful constructive upper bound when the supplied representation establishes positivity, normality and a bounded-width/orderable variable co-occurrence graph. It is not a theorem about arbitrary truth-table functions, gate count, circuit fan-out, local port multiplicity or DAG excess. In particular, variable occurrences in the resulting formula cannot be converted to a bound in `e=B−m+1` without controlling the formula expansion of the shared DAG.
