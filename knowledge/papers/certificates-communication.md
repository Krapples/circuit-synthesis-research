# Certificates, intersection matrices, rectangles, and KW games

*Literature batch; reviewed 2026-12-01. Scope owner: Luna High.*

## Executive synthesis

Several different mathematical objects are routinely called an “intersection matrix” or a
“rank bound.” Keep them distinct:

1. **Read-once certificate incidence:** for a monotone read-once AND/OR function, every true
   minterm and false maxterm meet in exactly one variable. This is a characterization theorem for
   the *function* (Gurvich; Karchmer–Linial–Newman–Saks–Wigderson), not a theorem about arbitrary
   shared circuits.
2. **Karchmer–Wigderson search relation:** rows and columns are opposite-value assignments; the
   parties find a coordinate on which they differ. Tree-protocol depth characterizes circuit depth,
   and protocol-tree size characterizes formula size. A separate dag-like communication-game
   theorem characterizes Boolean circuit size up to a constant factor. In the monotone version,
   rows/columns can be minterms/maxterms and the output coordinate lies in their intersection. That
   size theorem still does not supply the repository's local certificate-port/excess conversion.
3. **Rectangle partition rank:** if a field-valued matrix is a sum of (q) rectangle indicator
   matrices, each summand has rank at most one, hence ρ(M) ≤ q. This yields a lower bound on a
   rectangle partition number. It does not say that rank equals partition number, and it must not
   be confused with Boolean rank (rectangle cover number), fractional cover/partition number, or
   signed rank.
4. **Khrapchenko formula bound:** for chosen opposite-value sets (A,B), the number of Hamming
   distance-one edges between them gives (L(f) ≥ |E(A,B)|^2/(|A||B|)). Its proof/meaning uses
   formula structure and is not the same as taking algebraic rank of a certificate-intersection
   matrix.
5. **Quantum-query certificate-intersection complexity:** Zhang's `CI(f)` minimizes, over one
   valid certificate choice per input of a total Boolean function, the maximum overlap of chosen
   certificates on opposite-output inputs. It bounds the strength of Ambainis's `Alb_3` method
   (`Alb_3(f) ≤ √(N·CI(f))`), not circuit size or the rank of the repository's fixed
   minterm–maxterm matrix. See the [terminology audit](../reviews/certificate-intersection-complexity-terminology.md).

The repository's regional port argument combines pieces 1 and 3 with an additional region
decomposition and a global excess-counting argument. The sources reviewed here establish the
ingredients and important limitations, but not that combined theorem. The repository's
rank-tight family is a distinct sharpness construction for its proposed universal rank-versus-
excess inequality; no source reviewed here subsumes or refutes that construction.

## Definitions and translation guide

For a monotone Boolean function (f), a **minterm** is an inclusion-minimal set (S) of inputs
set to 1 forcing (f=1); a **maxterm** is an inclusion-minimal set (T) set to 0 forcing
(f=0). For a read-once formula, all variables are distinct leaves. For a shared circuit, a
source/gate can have multiple readers; “excess” in the repository is an edge/read redundancy
measure, and its value depends on trimming, connectedness, and whether unary NOT gates are counted.

A **rectangle** in a row-by-column matrix is (R=I\times J). Its indicator is the outer product
(1_I1_J^T), rank at most one over every field. If rectangles partition the one entries of a
0/1 matrix, then (M=\sum_{i=1}^q 1_{I_i}1_{J_i}^T) over any field, so
\(\operatorname{rank}(M)\le q\). The cover number may reuse one cells; the partition number may
not. A **fooling set** is a set of entries that no monochromatic rectangle can contain in pairs;
it lower-bounds a rectangle cover/partition but may be much smaller than rank in general.

For an arbitrary real matrix `M`, its real rank is the minimum `r` in a signed/unrestricted
rank-one decomposition `M=Σ_{j=1}^r u_jv_j^T` with real vectors. Factors may be negative and
their supports need not lie inside the 1-support, so this is an algebraic decomposition, not a
rectangle cover. For a 0/1 matrix, Boolean rank instead permits an overlapping cover of 1s using
all-one rectangles; binary rank corresponds to a disjoint partition. Every such partition gives
a signed rank-one sum over any field, hence `rank_F(M)≤bp(M)`, but there is no reverse equality.
In a deterministic communication protocol, monochromatic rectangles partition the full input
space; the 0/1 communication matrix is a sum of all-1 rectangle indicators, giving
`D_cc(f) ≥ ceil(log₂ rank(M_f))`. A sign matrix uses a different matrix (`±1` by output) and must
not be silently substituted for the local residual matrix.

For a total Boolean function (f), the KW relation has Alice hold (x\in f^{-1}(1)), Bob hold
\(y\in f^{-1}(0)), and requires an index (i) with (x_i\ne y_i). For monotone (f), encode
Alice's minterm as a set (S) of ones and Bob's maxterm as a set (T) of zeros; a valid answer
is (i\in S\cap T). The game is a search problem. Deterministic protocol *depth* corresponds
to formula/circuit depth; protocol leaves correspond to formula leaves for formulas. A general
shared circuit's size is not the number of protocol leaves under this theorem.

## Established theorems

### A. Minterm–maxterm intersection and read-once formulas

**Karchmer, Linial, Newman, Saks & Wigderson (1993), Theorem 1.1 / Theorem 2.6.** For a
monotone (f\) depending on every variable in (X), (f) is representable by a read-once AND/OR
formula iff every (S\in\mathrm{MIN}(f)) and (T\in\mathrm{MAX}(f)) satisfy
\(|S\cap T|=1\). The clutter formulation identifies this with blocker/anti-blocker equality and
P4-free graph conditions. The paper explicitly credits the characterization to Gurvich (1977,
1979/1982) and a different proof by Beynon–Paterson (1990, personal communication).

- **Model/assumptions:** monotone function, AND/OR tree, dependence on all declared variables;
  formula size is number of leaves. This is neither a complete-circuit sharing theorem nor a
  partial-promise theorem.
- **Proof idea:** induction on the read-once tree for the forward direction; the converse uses
  the clutter blocker/anti-blocker characterization to recover a disjoint-support decomposition.
- **Source status:** full mathematical sections reviewed in the IAS-hosted manuscript PDF:
  Theorem 1.1 on PDF p.1, Theorem 2.6 and induction/proof pages 3–7. Published source:
  *Discrete Mathematics* 114(1–3), 275–282 (1993), DOI
  [10.1016/0012-365X(93)90372-Z](https://doi.org/10.1016/0012-365X(93)90372-Z). Journal date
  1993-04-28. The reviewed manuscript copy bears a 2002 date; that is not its publication date.
- **Nonmonotone version:** section 4 defines signed 1-witnesses as disjoint sets fixed to 1 and 0
  and states a signed intersection characterization. The PDF text extraction omits the displayed
  condition, so this note does not restate it. Full PDF inspection indicated its proof proceeds by
  complementing a common set of variables to reduce to the monotone characterization; exact
  hypotheses/formula are marked **open for precise transcription**.

This classic result explains the *one common leaf* invariant in a read-once tree. In a regional
cut of a shared circuit, port occurrences become tree leaves. The repository's added step is to
map chosen global certificates to regional restrictions and prove their unique common route ends
at one primary or port occurrence. KLNSW does not supply that circuit-cut lemma.

### B. Circuit depth and communication: Karchmer–Wigderson

**Karchmer & Wigderson (1990), Theorems 2.1 and 2.2.** In the binary fan-in De Morgan basis
\(\{\land,\lor,\neg\}\), with negations only on input variables, define the search game on
disjoint sets (B_1\subseteq f^{-1}(1)), (B_0\subseteq f^{-1}(0)). The minimum communication
in bits to find a differing coordinate equals minimum circuit depth for the total function when
the sets are the full value classes (Theorem 2.1). For monotone (f), the minterm/maxterm
intersection game's communication complexity equals minimum monotone-circuit depth (Theorem
2.2). The authors note Yannakakis independently obtained the equivalence.

- **Proof invariant:** at an AND/OR gate, the player holding an input that makes the output
  “wrong” selects a child; one bit identifies the subproblem. Conversely a protocol tree gives a
  formula/circuit recursively. The monotone game preserves the direction (x_i=1,y_i=0).
- **Consequence:** depth lower bounds may be proved by communication lower bounds; KW games also
  give a protocol-leaf/formula-size correspondence when the protocol tree is measured by leaves.
  Do not infer shared-circuit *size* lower bounds from deterministic communication complexity
  alone.
- **Published record:** “Monotone Circuits for Connectivity Require Super-Logarithmic Depth,”
  *SIAM Journal on Discrete Mathematics* 3(2), 255–265 (May 1990), DOI
  [10.1137/0403021](https://doi.org/10.1137/0403021). Full text reviewed, especially pp.255–258
  (definitions and Theorems 2.1–2.2) and pp.260–265 (connectivity application). The paper proves
  monotone circuit depth \(\Omega(\log^2 n)\) for undirected (st)-connectivity, hence monotone
  formula size \(n^{\Omega(\log n)}\); this is an example/application, not a general small-input
  exact-synthesis algorithm.

### The global certificate matrix is a monotone-KW slack submatrix

Göös, Jain & Watson, “Extension Complexity of Independent Set Polytopes,” FOCS 2016; SIAM J. Comput. 47(1), 241–269 (2018), DOI [10.1137/16M109884X](https://doi.org/10.1137/16M109884X), define the monotone-KW slack matrix

\[
M[x,y]=\sum_{i:y_i=0}x_i-1,
\]

for true input `x` and false input `y` (ECCC TR16-070 Rev. 1, §§2.1–2.4, pp. 3–4). This equals the number of monotone-KW witnesses minus one, and its nonnegative rank connects to the `#∃−1` communication measure; the KW/extension-complexity relation controls its logarithm by monotone KW depth. For a minterm `S`, take `x=1_S`; for a maxterm `T`, take the maximal false assignment with `y_i=0` exactly on `T`. Then

\[
M[1_S,y_T]=|S\cap T|-1=H[S,T].
\]

Thus the repository's global `H` is exactly the minterm-row/maxterm-column submatrix of the established monotone-KW slack matrix. Göös–Jain–Watson show that restricting to minterms/maxterms changes nonnegative rank by at most additive `O(n)` (hence communication by `O(log n)`). This is an important equivalent formulation, but it does **not** imply the local ordinary-rank upper bound `rank(H)≤3e−1`: `rank(H)≤rank_+(H)` is only one-way, and the KW/extension-complexity relation is depth/communication-parameterized, not excess-parameterized. The regional projected matrix `D` and its port partition remain separate. See the [Luna equivalent-formulation audit](../reviews/certificate-rank-alternative-formulations-luna-followup.md) for exact translation and scope.

### C. Dag-like KW communication games characterize circuit size

**Sokolov (CSR 2017), Theorem 3.2.** Let \(f:\{0,1\}^n\to\{0,1\}\). There is a Boolean communication game for \(\mathrm{Bit}_f\) of size \(S\) iff there is a Boolean circuit for \(f\) of size \(O(S)\). For the monotone relation \(\mathrm{MonBit}_f\), a Boolean communication game of size \(S\) exists iff a monotone circuit for \(f\) has size \(S\) (ECCC TR16-202 Rev. 1, §3.2, Theorem 3.2; published as *Dag-like Communication and Its Applications*, CSR 2017, LNCS 10304, pp. 294–307, DOI [10.1007/978-3-319-58747-9_26](https://doi.org/10.1007/978-3-319-58747-9_26)).

- **Model:** the communication object is a DAG, not a protocol tree; its vertices carry Boolean local predicates over Alice's and Bob's inputs, and each valid nonterminal node has a valid child. Its size is graph size. The Boolean-game definition and rectangle interpretation are in ECCC §§2.1–2.2; the reduction to circuits is proved in §3.2.
- **Meaning:** this is the size-sensitive analogue of KW and is the right prior-art reference when comparing monotone circuit size with a certificate-pair communication game. It corrects an overly broad shorthand that all KW correspondences concern depth only.
- **Limit for the local rank bound:** The theorem does not state that the repository's residual matrix (D[S,T]=1-|S\cap T|) has a rectangle partition whose count is at most (3e-1). It also does not prove that each local DAG region induces exactly the required Boolean game, or aggregate region costs into the local excess. Those projection, port-partition and excess steps remain independent local obligations.
- **Review status:** full ECCC TR16-202 Rev. 1 text reviewed, especially §§2.1–2.2 and §3.2, Theorem 3.2 (PDF pp. 4–8); ECCC lists the report as revised 2016, with the PDF title-page date 2017-05-03. Peer-reviewed CSR 2017 publication metadata and DOI checked. No independent proof reconstruction.

Later lifting work strengthens the rectangle-DAG lower-bound toolbox without changing this local boundary. Garg–Göös–Kamath–Sokolov (ToC 2020, Theorem 1) lift arbitrary search-relation width through an index gadget: `rect-dag(S∘IND_m^n)=n^{Θ(w(S))}` for sufficiently large polynomial-size gadget parameter `m=n^δ`. De Rezende–Vinyals (CCC 2025, Theorem 11) prove a colorful-sunflower triangle-DAG lower bound ((m/(A|Σ|w(S)log(mn)))^{w(S)}) for `S∘IND_m^n`, also applicable to rectangle-DAGs because they are a special case. Their work explicitly keeps Boolean monotone rectangle-DAGs distinct from monotone-real triangle-DAGs. These are published tools for lower-bounding protocol DAG size on composed search relations; they do not construct our projected `D` matrix or port-occurrence partition. Full theorem and model comparison is in the [Luna rectangle-DAG follow-up](../reviews/monotone-rectangle-dag-luna-followup.md).

### D. Khrapchenko's bound, and its scope

**Khrapchenko (1971), formula lower bound.** For any (A\subseteq f^{-1}(1)) and
\(B\subseteq f^{-1}(0)), let (E(A,B)\) be opposite-output pairs differing in exactly one
coordinate. In the De Morgan formula model, the Khrapchenko quantity
\[
  \mathrm{Khr}(f)=\max_{A,B}\frac{|E(A,B)|^2}{|A||B|}
\]
is a lower bound on formula leaf complexity (L(f)). A canonical application chooses adjacent
parity layers and yields (L(\mathrm{PARITY}_n)\ge n^2\), tight up to the standard De Morgan
formula construction.

- **Proof viewpoint:** edge/certificate boundary counting through a formula tree; KW depth gives
  an elegant depth analogue, not a transfer of the size theorem to arbitrary circuits.
- **Source status:** original article is V. M. Khrapchenko, “A Method of Determining Lower Bounds
  for the Complexity of Π-Schemes,” *Matematicheskie Zametki* 10(1), 83–92 (1971); English
  translation *Mathematical Notes* 10(1), 474–479, DOI
  [10.1007/BF01747074](https://doi.org/10.1007/BF01747074). Original full text is hosted by
  MathNet, but the Russian original was not reviewed directly. The theorem statement and formula
  were reviewed in Filmus, Meir & Tal, 2023, section 7.2, Theorem 7.10 (ToC vol. 19, pp.31–32).
- **Publication state:** original 1971 paper published; 2023 treatment published in *Theory of
  Computing* 19(7), 1–51, DOI [10.4086/toc.2023.v019a007](https://doi.org/10.4086/toc.2023.v019a007).
- **Limit:** (L(f)) is formula size; a shared DAG can be strictly smaller than its unfolding.
  Neither the Khrapchenko quantity nor formula rank should be plugged into the repository's
  gate-excess formulas without a proved reduction.

### E. Fooling sets, rank gaps, and fractional biclique parameters

**Shigeta & Amano (2015 proceedings; arXiv version 2013), “Ordered Biclique Partitions and
Communication Complexity Problems.”** An ordered biclique partition of (K_N) allows each edge
to appear at most twice, with reversed endpoint sides when it appears twice. The paper constructs
one of size \(N^{1/2+o(1)}\), improving a prior (O(N^{2/3})) bound; Theorem 1 is stated for
\(K_{n^{2k-1}}\), and Corollary 1 gives \(bp_{1.5}(K_n)=n^{1/2+o(1)}\). Theorem 2 yields 0/1
matrices with fooling-set size at least rank\(^{2-o(1)}\); thus fooling-set size is not a proxy
for rank. The note says the quadratic exponent is tight for characteristic-two rank (citing
Friesen–Theis).

- **Review:** arXiv full text reviewed, sections 1–3, especially pp.1–4, Theorems 1–3. Published
  version: *Discrete Applied Mathematics* 184, 248–252 (31 March 2015), DOI
  [10.1016/j.dam.2014.10.029](https://doi.org/10.1016/j.dam.2014.10.029); preprint
  [arXiv:1311.6192](https://arxiv.org/abs/1311.6192), submitted 2013-11-22. Version history checked
  against the journal record and arXiv record.
- **Relevance:** warns against treating the repository's compatibility/clique (fooling-set-like)
  bound as equivalent to rank or exact partition. It offers no direct circuit theorem.

**Ghosal & Karrenbauer (2025), “Engineering Insights into Biclique Partitions and Fractional
Binary Ranks of Matrices.”** The paper studies fractional biclique partition/cover parameters and
Kronecker powers, not algebraic rank over a field. It defines fractional biclique partition and
cover via LPs and corresponding fractional binary/Boolean ranks. Its Theorem 2 bounds the
Domino's asymptotic fractional binary rank in \([2,2.372713]\); Lemma 3 proves
\[
 bp_f(A\otimes A')\ge\max\{bc_f(A)bp_f(A'),bp_f(A)bc_f(A')\}.
\]
The paper also states (i(A)\le bc_f(A)\le bp_f^\infty(A)\le bp_f(A)\le bp(A)), where (i(A)
\) is maximum isolated-one/fooling-set size. The matrix (D\) (the Domino) has fractional
partition number 2.5 while (D\otimes D\) has value 6, less than (2.5^2=6.25), so fractional
partition is not multiplicative under Kronecker product.

- **Review:** full text, definitions and relevant results in SEA 2025 paper pp.18:1–18:9 (PDF
  pp.321–329 of volume); Definitions/LPs p.18:3–4, Theorem 2 and Lemma 3 p.18:7, computational
  results p.18:9. Publication is *23rd International Symposium on Experimental Algorithms
  (SEA 2025)*, LIPIcs 338, Article 18, pp.18:1–18:12; published 2025-07-15, DOI
  [10.4230/LIPIcs.SEA.2025.18](https://doi.org/10.4230/LIPIcs.SEA.2025.18). Open access CC-BY;
  source code is [archived GitHub project](https://github.com/AngikarGhosal/FractionalBicliquePartitionBinaryRank).
- **Relevance:** broadens rank/rectangle vocabulary and shows fractional parameters can behave
  differently under products. It does not imply a stronger lower bound for the repository's
  finite regional matrices without solving an appropriate LP and proving the local-port
  interpretation.

**Watts (2006), “Fractional Biclique Covers and Partitions of Graphs.”** The paper studies
fractional cover (bc^*(G)) and partition (bp^*(G)), reports (bc^*\le bp^*\le\beta^*\),
and states that fractional cover improves the isolated-ones lower bound on Boolean rank. **Correction from batch 2 full-text review:** for a bipartite graph with adjacency matrix `A`, `bc*(G)` is an LP lower bound on Boolean rank `r_B(A)=bc(G)`; Theorem 2.2 proves `bc*(G) ≥ i(A)`, where `i(A)` is the largest set of isolated 1-entries (no all-1 rectangle contains two of them). Its example `T_5` (ones off diagonal) has `r_B=4`, `bc*=10/3`, `i=3`, strictly improving the isolated-ones/fooling-set count (Theorem 2.2, journal p.5; intro p.3). For partitions, `bp*(G)` imposes exact edge coverage and its LP dual permits negative edge weights; `bc* ≤ bp*` (Theorem 3.3, p.7), while `bp*(G) ≤ n/2` (Theorem 3.2, p.6) and can be weaker than eigenvalue bounds on `bp(G)` (discussion p.6). Full paper reviewed, §§1–5, pp.1–14. *Electronic Journal of Combinatorics* 13(1), R74 (published 2006-08-22), DOI [10.37236/1100](https://doi.org/10.37236/1100). These are Boolean cover/partition relaxations, distinct from field rank and signed real rank.

### F. Read-once-on-a-subset versus bounded readability

**Hellerstein (1993), “Functions that are read-once on a subset of their inputs.”** This is an
important semantic distinction: “read-once on Z” asks for an equivalent formula in which members
of Z occur at most once, while other variables can repeat. This does not bound fan-out of internal
circuit nodes, and is not simply the maximum occurrence count in one fixed formula. The paper
gives necessary and sufficient conditions for this subset property. This is a natural antecedent
to bounded-readability questions but not a direct result on the repository's circuit excess.

- **Source:** Lisa Hellerstein, *Discrete Applied Mathematics* 46(3), 235–251, 26 October 1993,
  DOI [10.1016/0166-218X(93)90105-W](https://doi.org/10.1016/0166-218X(93)90105-W).
- **Review:** bibliographic metadata and abstract reviewed; the full mathematical criteria were
  not reviewed in this batch. No theorem details claimed beyond the abstract's stated scope.

Searches also surfaced polynomial-time recognition/factoring of read-once functions from complete
DNFs using Gurvich's P4-free co-occurrence characterization, and coNP-completeness for recognition
from certain depth-three read-2 formulas. These are candidates for the queued read-k batch, but
concern recognizing a function's formula readability from a formula encoding, not synthesis of
small shared circuits from truth tables.

### G. A distinct read-k notion based on formal polynomial shadows

**Jukna (arXiv v3 2023; journal 2025), “Notes on Boolean Read-k and Multilinear Circuits.”** This paper's read-k is an explicitly semantic/syntactic hybrid, not the standard promise that each input has at most k occurrences in a fixed formula or that a wire has bounded fan-out. Given a monotone AND/OR DAG F, replace OR by + and AND by × to obtain its formal polynomial `P_F`. A prime implicant `t=∧_{i∈S}x_i` has a shadow monomial `∏_{i∈S}x_i^{d_i}`. The circuit is read-k iff every prime implicant has at least one shadow with all exponents `d_i≤k`; all other monomials can have arbitrary degrees (paper §2, arXiv HTML lines 71–85; §4). The intuition is limiting how much multiplicative idempotence is needed for each minterm witness.

- **Exact results:** For any monotone Boolean f, Theorem 1 gives `Arith(⌊A_f⌋) ≤ B_1(f) ≤ B*_1(f) ≤ Arith(A_f)`; when f is homogeneous, all three are equal (paper §5, PDF p.5 / HTML lines 318–324). `A_f` is the family of minterms/lowest ones; `⌊A_f⌋` denotes the homogeneous lower envelope. Theorem 2 identifies minimum read-1 monotone Boolean circuit size with minimum tropical `(min,+)` circuit size for the corresponding 0/1 minimization problem (paper §6). Theorem 3 says any multilinear De Morgan circuit for f yields a no-larger read-1 monotone circuit for its upward closure `f▽(x)=∨_{z≤x}f(z)`; for monotone f this is f itself (paper §7, PDF pp.11–12 / HTML lines 605–618). Theorem 4 gives equality of optimum sizes between multilinear De Morgan and read-1 monotone circuits for homogeneous monotone f (paper §7). Lemma 8 exhibits `Lines_{n,2}` with read-1 complexity `2^{Ω(√n)}` but read-2 complexity at most `2n` (paper §8, PDF pp.23–24 / HTML lines 591–595). Thus read-2 can be exponentially cheaper than read-1 even in this restricted monotone setting.
- **Model/detail:** All gates fan-in two, DAG sharing is allowed, constants excluded for nontrivial Boolean targets; size counts gates. Monotone circuit inputs are positive variables. De Morgan multilinearity means the two Boolean functions feeding every AND depend on disjoint variable sets (not bounded fanout). These definitions differ from the repository's complete-family port count and excess.
- **Bibliography/review:** Stasys Jukna, arXiv:2207.08701v3, revised 2023-11-21; full text reviewed (HTML sections 1–9 and PDF pages 1–31). Journal publication: *Discrete Applied Mathematics* 360, 307–327 (2025-01-15), DOI [10.1016/j.dam.2024.09.023](https://doi.org/10.1016/j.dam.2024.09.023). This is not the same as a read-k branching program or formula occurrence measure; the paper discusses branching-program variants and cites older separations in its conclusion.
- **Relation to regional ports / novelty:** These theorem transfers concern circuit-size models restricted by formal monomial shadows or syntactic/semantic multilinearity. They do not yield a bound on the number of port *occurrences* in a fixed regional cut, and they do not bound the repository's excess `e`. They are useful adjacent lenses: minterm families are central, and the paper explicitly relates minterm lower envelopes to monotone arithmetic complexity; however the local matrix `D_{A,B}=1−|A∩B|` and its port-rectangle partition remain a different invariant. No invalidation or subsumption found. Potential actionable direction: test whether a complete monotone region with small excess implies a read-k shadow property in the Jukna sense; this requires proving a reduction from sharing/fan-out to formal polynomial exponents and is currently open.

## Repository theorem comparison

### Regional certificate-port rank (`NOTES_PORT_CERTIFICATES.md`)

The local proof cuts repeated wires into regions. For complete monotone targets it projects true
minterms and minimal zero certificates onto a fixed primary set (S). If any projected pair
intersects in two primaries, the region is incompatible. Otherwise the residual 0/1 matrix is
\(D_{A,B}=1-|A\cap B|\). Each distinct port *occurrence* induces a rectangle, and the rectangles
partition the one-cells. Therefore every field rank (the implementation samples GF(2), GF(101))
lower-bounds local ports; exact rectangle partition, conflict clique, and provider constraints are
separate stronger tests.

**Prior-art relation:** a new independent pass found a closer theorem-level antecedent:
Gál–Pudlák's locally-intersecting certificate-pair rank method, in Jukna V7 §7.3,
Definition 7.6/Lemma 7.7. Under the explicit region translation (b_0=\) primary occurrences
and (b_1=\) port occurrences, its proof appears to subsume the local rank-to-port inequality:
each common-leaf rectangle covering a 1-cell must correspond to a port occurrence. This remains
conditional on proving that the repository's projected certificate families satisfy the lemma's
single-intersection hypotheses in the occurrence-expanded tree. The source does not state the
repository's DAG cut, port accounting, or global excess theorem. See the [independent prior-art
and sharpness audit](../reviews/certificate-sharpness-prior-art-batch.md).

The conversion \(e\ge\max(k-1,\sum_i p(S_i)-k+1)\) from region ports to excess is not established
by the sources reviewed in this note. Potential status: **application of established
locally-intersecting rank machinery plus a new/unverified DAG aggregation**; novelty of the combined
theorem remains unresolved. Its hypotheses are complete monotone certificate families. It does not
currently apply to partial-label tables or NOT-enabled synthesis.

### Rank-tight family (`NOTES_COMPLETE_FRONTIER.md`)

The repository records a guarded circuit family with (6e+1) essential inputs, (7e) binary
gates, and a certificate-intersection minor of rank (3e-1), matching its general upper rank
bound and refuting universal \(\operatorname{rank}(H)\le2e\). It records explicit minor construction
through (e=12), minimality checks, and full truth-table checks for (e=1,2). The communication/
rectangle papers reviewed here do not address this specific circuit family or its invariant. Novelty
is **unresolved**, not established by absence of a match.

### Affine certificate spaces and completion

The repository's typed affine rank and completion work operates on certificate vectors/subspaces
over (\mathbb F_2\), with a separate quotient deficit for completion. The rank theorem for
rectangle partitions applies to matrices over any field, but says nothing about the affine-hull
intersection and coordinate-component reconstruction. Keep the affine completion deficit
separate from cofactor distinction counts and from rectangle partition rank. No source above
subsumes the repository's completion algorithm.

**Rank-tight-family comparison:** The external inequality `rank(M) ≤ bp(M)` does not say
`bp(M)=rank(M)`, and the local family only establishes equality against its stated `3e−1` rank
upper bound. It does not establish tightness of exact partition or fractional partition. A targeted
next audit should calculate rational rank, `bp_f`, and `bp` for the constructed minors and ask
whether they imply a stronger excess bound. No literature result reviewed here invalidates the
family or closes this gap.

**Batch-2 fractional refinement:** every valid regional port decomposition is an integral rectangle
partition of its residual 1-cells. Therefore it also gives a feasible primal solution for the
fractional biclique-partition LP `bp_f(D)`, so `ceil(bp_f(D))` is a sound lower bound on integer
ports. The Watts/Ghosal LP duals give rational edge-weight certificates: for `bp_f`, weights may be
signed and each rectangle's total weight is at most one; for fractional cover `bc_f`, edge weights
are nonnegative and each rectangle total is at most one. These are candidates to strengthen the
sampled-field rank bound on particular matrices, but no dominance over rational or modular rank is
established here. LP optimality alone also does not establish that a rectangle is compatible with a
region's actual port semantics; the local certificate identity remains the bridge obligation.

## What does not transfer automatically

- A theorem for complete monotone minterms/maxterms is not valid for arbitrary partial labels just
  by treating each supplied row as a minimal certificate. A repository counterexample is positive
  row `11`, negative row `00`: labeling both as certificates would rule out a two-primary AND,
  despite the AND satisfying the partial specification.
- Read-once exact intersection (|S\cap T|=1) does not apply to a region with port leaves that may
  repeat sources elsewhere, nor does global projection preserve the exact count without the
  region proof.
- A matrix rank bound lower-bounds the number of rectangles only after a valid decomposition of
  that exact matrix into rectangle indicators is proved. Rank of a different intersection matrix
  is not interchangeable with communication-matrix rank.
- Rectangle *cover*, disjoint partition, fractional partition, and signed linear decomposition
  are distinct. A signed rank decomposition can use negative coefficients and non-Boolean factors;
  it is not a count of valid port occurrences. Fractional certificates can lower-bound an LP
  relaxation, not an integer circuit count absent a rounding/reduction theorem.
- KW communication gives depth. Formula-size protocols concern formulas; neither conclusion
  automatically bounds the size of arbitrary fanout-sharing DAG circuits.
- Fooling-set/clique lower bounds and rank lower bounds can differ by nearly a quadratic factor.
  Exact partition can be stronger than both on small matrices (as the repository's 4x4 and 6x6
  examples already demonstrate).

## Actionable research opportunities

1. **Proof reuse:** formalize the field-generic rank-≤-rectangle-partition lemma once in Lean; feed
   it an explicit rectangle factorization certificate for each regional residual matrix. Audit
   matrix orientation (rows=positive certificates, columns=negative certificates), field coercions,
   and whether zeros are excluded from each rectangle.
2. **Generalize beyond exact rank:** compare rational rank, rank over selected finite fields,
   GF(2) affine/typed ranks, fractional biclique-cover LP duals, and fractional-partition LPs on
   the same regional matrices. Round only at the end (`ceil` of a proven lower bound on integer
   ports); do not assume these parameters are comparable without a proved inequality. Measure
   actual added strength before enabling pruning.
3. **Use rectangle partitions as certificates:** generate a partition/minimum cover dual witness
   for each region and produce a small independently checkable certificate; it may be easier to
   audit than the capped exact-cover search.
4. **Provider-aware LP:** encode source-support eligibility as zeroed cells/rectangles, then solve
   the fractional or integer cover problem. Any strengthening must preserve the repository's
   full certificate identities when two global certificates have the same projection.
5. **Sharpness search:** compare (3e-1) family blocks with rank/fooling-set separation examples.
   Determine whether abstract matrix extremizers can be realized as valid minimal certificate
   intersections of monotone AND/OR circuits under the same excess budget.
6. **Model separation:** retain distinct reports for complete monotone, complete signed
   AND/OR/NOT, and partial-promise inputs. The read-once and minterm/maxterm results are not
   evidence for partial-promise soundness.
7. **Read-k follow-up:** distinguish formula readability (variable occurrences in trees) from
   fanout/bounded occurrence of circuit wires. Review the Gurvich read-once recognition hardness
   results and the specific read-k algorithms before attempting a theorem transfer.

## Bibliographic and review ledger

| Source | Persistent identifier / publication | Review grade | Key location |
|---|---|---|---|
| Karchmer–Linial–Newman–Saks–Wigderson, “Combinatorial Characterization of Read-Once Formulae” | DOI 10.1016/0012-365X(93)90372-Z; *Discrete Math.* 114(1–3), 275–282 (1993) | Full text, manuscript copy; Theorem 4.1 display OCR incomplete | PDF pp.1, 3–7 |
| Karchmer–Wigderson, “Monotone Circuits for Connectivity Require Super-Logarithmic Depth” | DOI 10.1137/0403021; *SIAM J. Discrete Math.* 3(2), 255–265 (1990) | Full text | Theorems 2.1–2.2, pp.256–258; application §4 |
| Khrapchenko, “Method of Determining Lower Bounds for the Complexity of Π-Schemes” | DOI 10.1007/BF01747074; *Math. Notes* 10(1), 474–479 (1971 translation) | Theorem reviewed via later full-text exposition; original Russian not reviewed | Filmus–Meir–Tal 2023, §7.2, Thm. 7.10 |
| Filmus–Meir–Tal, “Shrinkage under Random Projections, and Cubic Formula Lower Bounds for AC0” | DOI 10.4086/toc.2023.v019a007; *Theory of Computing* 19(7), 1–51 (2023) | Full text for Khrapchenko and later formula context | §7.2, pp.31–32 |
| Shigeta–Amano, “Ordered Biclique Partitions and Communication Complexity Problems” | DOI 10.1016/j.dam.2014.10.029; *Discrete Appl. Math.* 184, 248–252 (2015); arXiv:1311.6192 | Full text | §§1–3; Thms. 1–3 |
| Ghosal–Karrenbauer, “Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices” | DOI 10.4230/LIPIcs.SEA.2025.18; SEA 2025, LIPIcs 338, Article 18, 18:1–18:12 | Full text | Definitions, Thm. 2, Lemma 3, pp.18:3–9 |
| Valerie L. Watts, “Fractional Biclique Covers and Partitions of Graphs” | DOI 10.37236/1100; *Electronic J. Combin.* 13(1), R74 (2006) | Full text, §§1–5 | Thms. 2.1–2.2, pp.4–5; Thms. 3.1–3.3, pp.6–7 |
| Lisa Hellerstein, “Functions that are read-once on a subset of their inputs” | DOI 10.1016/0166-218X(93)90105-W; *Discrete Appl. Math.* 46(3), 235–251 (1993) | Abstract/metadata only | Full criteria review pending |
| Stasys Jukna, “Notes on Boolean Read-k and Multilinear Circuits” | DOI 10.1016/j.dam.2024.09.023; *Discrete Appl. Math.* 360, 307–327 (2025); arXiv:2207.08701v3 | Full text, HTML §§1–9 and PDF pp.1–31 | Read-k §2; Theorems 1–4 §§5–7; Lemma 8 §8 |

## Search and citation trail

Queries used this batch included: “Karchmer Wigderson 1990 monotone circuits communication
complexity formula size theorem read once pdf”; “Khrapchenko lower bound formula complexity
certificate intersection matrix”; “read-k Boolean formulas certificate intersections bounded
occurrences”; “Schneider SEA 2025 DOI”; “rank fooling-set rectangle partition”; and citation
follow-ups from KLNSW 1993, Karchmer–Wigderson 1990, the 2023 *Theory of Computing* formula
survey, SEA 2025, and Watts 2006. Batch 2 added queries “read-k Boolean circuits formal polynomial shadow Jukna”, “fractional biclique partition LP signed dual”, “read once minterm maxterm intersection theorem Gurvich”, and citation follow-up from Jukna's references on Razborov monotone bounds, multilinear circuits, and read-k branching programs. Hellerstein's paper remains abstract-only; no result from it is used beyond its scoped description.

## Classification summary

| Claim/result | Mathematical correctness | Publication status | Relation/novelty |
|---|---|---|---|
| Exact one-intersection iff monotone read-once (all variables essential) | Established theorem | Journal publication; original Gurvich antecedents cited | Classical, not new |
| KW protocol depth = De Morgan/monotone circuit depth | Established theorem for stated basis | SIAM J. Discrete Math. 1990; Yannakakis independent | Classical, not a shared-circuit size bound |
| Khrapchenko formula lower bound | Established theorem | Published 1971, reviewed via published 2023 exposition | Classical formula result |
| Rank ≤ rectangle partition number | Elementary rank argument; source corroborated by standard communication literature | Textbook/standard; no dependence on SEA paper | Classical, not novel |
| Fractional biclique cover/partition inequalities and tensor-power results | Published theorem(s); reviewed in full | SEA 2025 | Adjacent tool, not an existing regional circuit bound |
| Fractional biclique cover/partition LP relaxations | Published theorems; full Watts 2006 paper reviewed | EJC 2006; SEA 2025 develops matrix/fractional-rank variants | Potentially stronger local regional-matrix lower bounds; no measured local LP result yet |
| Jukna formal-polynomial read-k | Published theorem set; full paper reviewed | DAM 2025 / arXiv v3 | Different parameter from region ports and circuit excess; no direct transfer |
| Repository regional residual/port/excess combination | Local theorem/proof and independent checks as described in local note | Local | Potential extension/application; novelty unresolved |
| Repository (3e-1) sharpness family | Local construction and bounded regressions as described in local note | Local | Potentially original; novelty unresolved |
