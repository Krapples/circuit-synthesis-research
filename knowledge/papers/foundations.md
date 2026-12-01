# Circuit complexity foundations: lower bounds, elimination, and barriers

*Source-review batch · 2026-12-01*

This is a consolidated working note for the foundations most relevant to repository lower bounds:
gate bases and size conventions, explicit lower bounds, gate elimination, monotone circuits,
formula shrinkage, and proof barriers. It records selected primary sources rather than an exhaustive
history. Each result is scoped to its exact basis, function promise, and size measure.

## Model discipline

The usual general binary basis $B_2$ contains all 16 Boolean functions of two inputs; $U_2$
excludes XOR and XNOR. The De Morgan basis allows AND/OR with input/output negations, often counting
binary gates while NOTs are free. Monotone circuits use AND/OR only. These bases have different
exact size measures. For instance, $B_2$ simulates in $U_2$ with at most a factor-three overhead,
and parity shows that factor can be tight; a $cn$ theorem in one model cannot be silently
transferred to another.

The repository's work spans at least three cost models: binary AND/OR gates with free NOTs,
counted-NOT AND/OR circuits, and monotone AND/OR circuits. PEqualNP uses a counted AND/OR/NOT
formal model with some free/degenerate features. Read the exact comparison in
[NOTES_SAT_ENCODING_BOUNDS.md](../../sat-search/NOTES_SAT_ENCODING_BOUNDS.md) before transferring
any external gate count.

## Established explicit lower bounds and their scope

### General unrestricted $B_2$ circuits

Shannon's counting argument proves that almost all $n$-variable Boolean functions require
$\Omega(2^n/n)$ gates, but it does not give a particular efficiently computable hard function.
For explicit functions in $P$, gate elimination had long yielded only linear bounds with a small
constant. The main result, as of the current reviewed sources, is Om Swostik Mishra and Rahul
Santhanam, **“An Explicit $4n-O(\log n)$ Size Lower Bound against General Boolean Circuits,”**
Electronic Colloquium on Computational Complexity, Report 2026/260, Revision 1 (2026), 31 pages.
Persistent source: [ECCC report and revision](https://eccc.weizmann.ac.il/report/2026/260/).
The full Rev. 1 PDF was reviewed (especially pp. 1–6, 9–21 and the bibliography); this is an ECCC
technical report, not represented here as a peer-reviewed conference publication.

**Theorem 1.1 (PDF p. 2):** There is an $F\in P$ requiring $B_2$ circuits of size
$4n-O(\log n)$. More generally, the paper derives $4n-O(d)$ for any Boolean function that is
an affine disperser for dimension $d$, and instantiates this using an explicit polynomial-time
affine disperser with $d=O(\log n)$ (Theorem 1.1 discussion, PDF p. 2). Here an affine disperser
for dimension $d$ is nonconstant on every $d$-dimensional affine subspace of
\(\mathbb F_2^n\).

**Technique.** It is a gate-elimination proof with an amortized potential. The key change is to make
substitutions in a dynamically changing space of independent parameters that specify input values,
rather than directly substituting only input variables. This permits handling bottlenecks without
always explicitly making the corresponding substitution. The local analysis exploits affine/XOR
structure and simplification around AND-type gates. The paper describes this as a simplification of
the prior 3.1n analysis as well as a stronger constant (PDF pp. 2, 5–10).

**Version history and antecedents.** Rev. 1 explicitly says its earlier version obtained
$(3.5n-O(\log n))$, improved here to $(4n-O(\log n))$ (abstract, PDF p. 1). It situates the work
after Demenkov–Kulikov's $(3n-o(n))$, Find–Golovnev–Hirsch–Kulikov's
$((3+1/86)n-o(n))$, and Li–Yang's $(3.1n-o(n))$. It cites its own earlier-version reference [39]
as the 3.5n step; the exact earlier report identifier should be checked against the ECCC revision
history before recording a separate bibliographic entry.

The immediate peer-reviewed predecessor is Jiatu Li and Tianqi Yang, **“3.1n − o(n) Circuit
Lower Bounds for Explicit Functions,”** STOC 2022, pp. 1180–1193, DOI
[10.1145/3519935.3519976](https://doi.org/10.1145/3519935.3519976), also [ECCC TR21-023](https://eccc.weizmann.ac.il/report/2021/023/).
The ECCC full text was reviewed at Theorem 1.1 and the affine-disperser/case analysis (PDF pp. 1–3).
It proves $(3.1n-o(n))$ for an affine disperser of sublinear dimension over $B_2$. The authors
improve the preceding $((3+1/86)n-o(n))$ gate-elimination analysis by reducing the number of
troubled/bottleneck gates, using local topology and connected eliminated gate structures. The
STOC proceedings metadata and DOI were independently checked.

**Earlier basis-specific record:** Kazuo Iwama and Hiroki Morizumi, “An Explicit Lower Bound of
\(5n-o(n)\) for Boolean Circuits,” MFCS 2002, LNCS 2420, pp. 353–364, DOI
[10.1007/3-540-45687-2_29](https://doi.org/10.1007/3-540-45687-2_29). The source full text was
identified, but the main theorem was reviewed here via Mishra–Santhanam's detailed synopsis rather
than line-by-line in the MFCS paper. It proves \(5n-o(n)\) for a strongly-two-dependent family in
\(U_2\), equivalently AND/OR gate count with NOT free. This is a different basis from \(B_2\); it
does not dominate the \(4n-O(\log n)\) theorem in the stronger \(B_2\) model. Do not conflate it
with the four-author Lachish–Raz–Iwama–Morizumi STOC 2001 paper, whose published title/result is
\(4.5n-o(n)\) (DOI [10.1145/380752.380832](https://doi.org/10.1145/380752.380832)); the 5n result
is a later improvement for the same strongly-two-dependent family.

### Classical gate-elimination facts and the method's ceiling

The preprint literature and standard text describe gate elimination as repeated restrictions that
preserve a nontrivial residual target while removing gates; the potential may include gate count,
input count, gate types, and structural/bottleneck terms. A proof needs (i) a class of allowed
substitutions, (ii) a measure that provably decreases under a selected restriction, and (iii) a hard
function nonconstant under all those restrictions. Merely finding that a restriction simplifies a
circuit is insufficient: one must count the decrease, handle output/dead/degenerate gates, and prove
the restricted target retains the required promise.

Alexander Golovnev, Alexander S. Kulikov, Alexander V. Smal, and Suguru Tamaki, **“Gate
Elimination: Circuit Size Lower Bounds and #SAT Upper Bounds,”** *Theoretical Computer Science*
719 (2018), 46–63, DOI [10.1016/j.tcs.2017.11.008](https://doi.org/10.1016/j.tcs.2017.11.008).
Full author PDF reviewed: [paper](https://www.golovnev.org/papers/gate_elimination.pdf), especially
Theorem 3.1 (PDF p. 15), discussion and applications (pp. 18–21), and sections 4–5. A preliminary
version appeared at MFCS 2016; journal publication is 2018.

Their reusable framework fixes a circuit class \(\Omega\), substitutions \(\mathcal S\), and
complexity measure \(\mu\). For every normalized circuit, algorithmically find a substitution with
a splitting vector from a finite set, or one that trivializes the output. Theorem 3.1 turns these
splitting vectors into both a #SAT algorithm with time $O^*(\gamma^{\mu(C)})$ and lower bounds
for functions dispersing the source family induced by \(\mathcal S\) (PDF p. 15). They instantiate
average-case lower bounds $3.24n$ for $U_2$ and $2.59n$ for $B_2$ (the latter for a
quadratic disperser whose needed explicit construction is not known in their paper), and faster
than (2^n) #SAT algorithms for circuits up to the corresponding thresholds $3.24n$ ($U_2$)
and $2.99n$ ($B_2$) (abstract, PDF pp. 1, 4–5). This result is a general framework for
connecting elimination and algorithms, not a stronger worst-case explicit (B_2) theorem than the
affine-disperser sequence above.

Convergent simplification can make these proofs more amenable to machine checking. Marco Carmosino,
Ngu Dang, and Tim Jackman, **“Convergent Gate Elimination and Constructive Circuit Lower Bounds,”**
arXiv:2602.17942, v1 submitted 2026-02-20, [arXiv record](https://arxiv.org/abs/2602.17942).
Full preprint reviewed (not counted here as peer-reviewed publication; no venue was verified in this
batch). Theorem 3.14 proves convergent term-graph rewriting for De Morgan circuits, with and without
collapse, under isomorphism/bisimulation respectively (preprint §3.3). It gives a structured
reproof of Schnorr's exact $3(n-1)$ De Morgan gate lower bound for parity (Theorem 5.2 and
Appendix C), and a constructive refuter for that proof (Theorem 5.4). The paper explicitly reports
that similar convergent simplification does not hold for $U_2$ and $B_2$ (section 4). Its exact
contributions are the rewrite-system formalization and constructivity, not an improved gate-count
bound. The authors identify proof-assistant verification as a natural next step; Lean formalization
is an actionable match for this repository.

Important caution from the general literature: finite local elimination templates can top out at a
linear constant. For example, Stockmeyer's Mod-3 result is (2.5n-O(1)), while Mod-3 has a
(3n+O(1)) circuit; the 2026 Mishra–Santhanam survey notes that this specific analysis cannot
establish a (3n+\omega(1)) lower bound for Mod-3 (PDF p. 3). Progress beyond a function's own
size or a restriction method's amortized potential requires a new property/target, not just more
case enumeration.

### Monotone circuit complexity is a different regime

Noga Alon and Ravi B. Boppana, **“The Monotone Circuit Complexity of Boolean Functions,”**
*Combinatorica* 7(1) (1987), 1–22, DOI
[10.1007/BF02579196](https://doi.org/10.1007/BF02579196). Full published-paper PDF reviewed:
[source](https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20monotone%20circuit%20complexity%20of%20Boolean%20functions.pdf),
especially pp. 1–3. Building on Razborov's approximation method, for clique on an (m)-vertex
graph with (s=\lfloor(m/(8\log m))^{2/3}\rfloor), they prove monotone circuit size
\(\exp(\Omega((m/\log m)^{1/3}))\); for fixed (s), the lower bound is
\(\Omega(m^s/(\log m)^s)\) (paper p. 2). These are much stronger than general-circuit explicit
linear bounds, but apply to the monotone basis and specific clique/approximation problems. They do
not transfer to circuits with NOT gates.

### Formula shrinkage and formula lower bounds

Avishay Tal, **“Shrinkage of de Morgan Formulae by Spectral Techniques,”** FOCS 2014, pp. 551–560,
DOI [10.1109/FOCS.2014.65](https://doi.org/10.1109/FOCS.2014.65); preprint ECCC Report TR14-048,
original report 2014, revision 1 2016, [ECCC record](https://eccc.weizmann.ac.il/report/2014/048/).
Full mathematical text was reviewed via the ECCC-linked PDF and publication metadata checked against
the DOI. The shrinkage theorem states that for any Boolean function,
under a random restriction retaining each variable with probability $p$, expected minimum De
Morgan formula size shrinks by a factor $O(p^2)$, and exponent 2 is tight. The proof uses Fourier
spectral concentration plus the connection between De Morgan formula size $L(f)$ and bounded-error
quantum query complexity $Q_2(f)\le O(\sqrt{L(f)})$ (revised paper abstract and §1; see also
Tal's detailed theorem discussion). This tight shrinkage underlies an
\(\Omega(n^3/(\log^2 n\log\log n))\) formula lower bound for Andreev's explicit $P$ function
as reported in the revision (ECCC summary; paper §7). The repository's formula-free, shared-circuit
gate bounds cannot inherit formula shrinkage directly: formula trees disallow sharing.

## Proof barriers

Alexander A. Razborov and Steven Rudich, **“Natural Proofs,”** *Journal of Computer and System
Sciences* 55(1) (1997), 24–35, DOI
[10.1006/jcss.1997.1494](https://doi.org/10.1006/jcss.1997.1494). Conference version STOC 1994.
The full published text was reviewed: [PDF](https://www.cs.toronto.edu/tss/files/papers/1-s2.0-S002200009791494X-main.pdf),
especially §2–4. Under the existence of sufficiently strong pseudorandom functions, a “natural”
property (constructive, large, useful against a circuit class) cannot prove superpolynomial lower
bounds against general circuits; the paper also gives an unconditional limitation for exponential
lower bounds for discrete logarithm (paper pp. 24–35). This is not a ban on all proofs or on
specialized finite-circuit statements. It is relevant when a proposed broad lower-bound technique
combines efficient decidability of a property with largeness and usefulness.

## Comparison with repository results

| Repository result | Closest external mathematics | Comparison / status |
|---|---|---|
| Free-NOT $B\ge 4n/3-3$ SAT lower bound in `NOTES_SAT_ENCODING_BOUNDS.md` | General explicit $B_2$ lower bounds now $4n-O(\log n)$ for affine dispersers; bases differ | No contradiction: target is a particular encoding language and argument reduces it to $(3q)$-pair XNOR under essential restrictions; it is not a universal lower bound for all P functions. Coefficient is weaker than affine-disperser record but exact specialized Lean theorem may still be independently useful. Ensure transfer from free-NOT binary-gate cost to counted external circuit size remains one-way and proved. |
| XNOR gate elimination / excess restriction / robust block product in `NOTES_SAT_ENCODING_BOUNDS.md` | Schnorr's parity elimination, general gate-elimination frameworks, 2026 convergent rewrites | Core ideas are classical; repository contributions may be formalized variants and target-specific strengthening. Compare each exact lemma's assumptions and basis before novelty claims. Internal Lean proof is a new formalization/application if it is independently checked, not a new general theorem by default. |
| `Module.lean` raw pair contraction and peel | Boolean functional decomposition / canalizing-variable elimination | The reviewed sources do not supply this exact minimum-size identity in the repo's model. Literature search for decomposition-specific exact circuit-size preservation remains open. Local Lean proof status is stronger evidence for correctness than an external citation. |
| First-gate, signed-region and certificate regional bounds | Gate elimination and monotone approximation provide methods but not these precise statements | No subsumption found in this selected foundational batch. Their scopes (partial labels, NOTs, repeated regions) require separate prior-art searches. |
| Essential-support and degree-based results in `NOTES_THEORY_RESULTS.md` | Standard dependence bound and algebraic degree under projections are broad antecedents | Need a dedicated algebraic-circuit/circuit-degree review before any novelty conclusion; this batch only surveyed gate elimination. |

## Actionable transfers and open questions

1. **Formalizable elimination library:** encode substitutions as a circuit transformation with a
   potential ledger (gate count, inputs/essential support, gate-type counts, cycles/excess), then
   prove a generic induction theorem: if every nontrivial restricted target admits a restriction
   decreasing potential by (c), then size is at least (c) times the number of valid steps.
   Separate target resilience from circuit simplification, as in the published elimination framework.
2. **Independent affine parameters:** the Mishra–Santhanam idea suggests investigating whether
   PEqualNP string positions or repeated-pair gadgets can be parameterized by a moving linear basis,
   enabling restrictions that isolate gates inaccessible through direct bit fixing. This is only a
   research direction; the current SAT lower-bound proof does not establish such a representation.
3. **Potential function audit:** compare repository cycle-rank excess $B-m+1$ with elimination
   measures $s+i$, weighted gates, and affine-parameter dimension. Search for a single potential
   that accounts simultaneously for binary gate deletions and loss of essential inputs, while
   guarding against invalid identifications (the local notes already flag identification as a
   failure case for excess monotonicity).
4. **Convergent rewriting and Lean:** the 2026 term-graph rewrite framework may simplify the local
   proof of `bypass_many`, first-gate elimination and constant folding. However its non-confluence
   result for $B_2/U_2$ cautions against assuming a unique canonical normal form in the full binary
   basis. A repository implementation should either use a De Morgan/free-NOT representation with
   an explicit one-way transfer theorem or keep rewrite-order invariants explicit.
5. **Natural proof screen:** for any proposed explicit lower-bound method, record whether its
   hard-function property is constructive, large, and useful for an entire circuit class. This
   diagnoses a possible natural-proofs barrier but does not invalidate finite exact lower bounds or
   the present specialized PEqualNP theorem.
6. **Do not import formula shrinkage into DAGs:** Tal's (p^2) shrinkage relies on formula structure.
   A DAG's shared subcircuits may be exposed repeatedly after restrictions; any transfer needs a
   fanout-sensitive theorem or an explicit unsharing cost.

## Review ledger

| Source | Review level | Mathematical correctness | Publication status | Novelty relation |
|---|---|---|---|---|
| Mishra–Santhanam, ECCC 2026/260 Rev. 1 | Full text, key sections and citations | Theorem statement verified in report; no independent proof reconstruction | ECCC report Rev. 1; peer-reviewed venue not found in this review | New strongest $B_2$ explicit linear coefficient source for context; not subsuming the specialized SAT target |
| Li–Yang, STOC 2022 / ECCC TR21-023 | Full text, main theorem and proof overview | Theorem 1.1 read | Peer-reviewed STOC 2022 | Predecessor improved by Mishra–Santhanam |
| Golovnev–Kulikov–Smal–Tamaki, TCS 2018 | Full text, theorem framework and applications | Theorem 3.1 read | Peer-reviewed TCS; MFCS 2016 preliminary version | Standard reusable framework; no stronger explicit worst-case bound than later affine-disperser results |
| Carmosino–Dang–Jackman, arXiv:2602.17942 | Full preprint theorem and parity proof | Statements read; not independently checked | arXiv preprint; venue unresolved here | Formal rewrite contribution and constructive proof, not better size lower bound |
| Alon–Boppana, Combinatorica 1987 | Full paper, key bound sections | Main clique bounds read | Peer-reviewed Combinatorica | Foundational monotone-only comparison |
| Tal, FOCS 2014 / ECCC TR14-048 Rev. 1 | ECCC full text/summary; shrinkage theorem and application | Main shrinkage statement reviewed | Peer-reviewed FOCS 2014; ECCC report version also available | Formula-only shrinkage; not directly applicable to DAG circuits |
| Razborov–Rudich, JCSS 1997 | Full published text, barrier sections | Barrier theorem read | Peer-reviewed JCSS; STOC 1994 version | Methodological limitation, conditional as stated |

### Search and citation trail

Queries included: “gate elimination method Boolean circuits”; “explicit circuit lower bound
affine disperser 3.1n”; “4n-O(log n) general Boolean circuits ECCC”; “monotone circuit complexity
clique approximation Razborov Alon Boppana”; “de Morgan formula shrinkage exponent 2 Tal”; and
“natural proofs Razborov Rudich JCSS”. Sources followed: ECCC report 2026/260 references [17,19,20,34]
to Demenkov–Kulikov, Find et al., and Li–Yang; the Li–Yang STOC/ECCC text follows its gate-elimination
antecedents; Alon–Boppana builds on Razborov's approximation method; Tal cites Håstad and quantum
query/formula-size connections. The earlier repository batch already covers KLNSW read-once
characterization and Jukna rank/rectangle machinery; see
[certificates and communication note](certificates-communication.md).

## Batch 2: monotone complexity, bounded occurrence, degree, formulas, and barriers

This batch extends the foundations survey to monotone circuits, read-k formulas, algebraic degree under restrictions, formula shrinkage, and lower-bound barriers. The cited scopes are intentionally separate: monotone AND/OR circuits, De Morgan formula trees, unrestricted B2 DAG circuits, and affine restrictions are not interchangeable models.

### Monotone circuits: clique and explicit-function bounds

Monotone circuit size counts AND/OR gates and excludes NOT. Razborov's approximation method established strong monotone lower bounds for CLIQUE. Alon–Boppana's 1987 full analysis proves that for fixed clique parameter s, CLIQUE on m-vertex graphs needs Ω(m^s/(log m)^s) gates, and for s=floor((m/(8 log m))^(2/3)), size exp(Ω((m/log m)^(1/3))) (Theorem 1 and corollaries, Combinatorica 7(1), pp. 1–22). The parameter m counts vertices; the graph has binom(m,2) edge inputs. These bounds do not transfer to nonmonotone B2 circuits.

Cavalar–Kumar–Rossman (Algorithmica 2022, §2 and Theorem 5) use robust sunflowers in the approximation method. They obtain explicit monotone functions on N variables with monotone circuit size exp(Ω(sqrt(N)/log N)); for CLIQUE on m vertices they prove m^(Ω(k)) for k ≤ m^(1/3−δ), fixed δ>0. Their discussion gives a technique-specific sqrt(N)-scale ceiling for the p-biased sunflower route, not a general monotone lower-bound barrier.

Two CCC 2025 papers advance clique bounds by different methods. Błasiok–Meierhöfer, Theorem 3 and Corollary 5, show that for k ≤ m^(1/2−δ)/(log m)^2, monotone CLIQUE_k needs m^(Ω(δ²k)) gates (m vertices). Their promise theorem separates G(m,p), p=m^(−2/(α−1)), from a graph with an isolated β-clique when αβ < m^(1−δ)/log m, requiring m^(Ω(δ²α)) gates. de Rezende–Vinyals use colourful-sunflower lifting: Theorem 3 gives monotone clique-colouring promise lower bounds (p. 4), and Theorem 10 gives an explicit f in P requiring exp(Ω(N^(1/3−o(1)))) monotone gates (p. 16). Błasiok–Meierhöfer's 2^(~Ω(sqrt(m))) bound in vertices translates to 2^(~Ω(N^(1/4))) in edge-input width N=Θ(m²). These results remain monotone-only. The colourful-sunflower work notes lifting overhead and artificial composition as limitations.

The 2025–26 second pass adds a stronger CLIQUE bound and a new matching bound; full theorem assumptions and proof limits are in [the monotone lower-bound review](../reviews/monotone-lowerbounds-second-pass.md). Błasiok–Meierhöfer optimize monotone CLIQUE to 2^(~Ω(sqrt(m))) for an m-vertex graph (input width Θ(m²)). Cavalar–Göös–Riazanov–Sofronova–Sokolov prove bipartite perfect matching on an n×n adjacency matrix requires 2^(n^(1/3−o(1))) monotone AND/OR gates, improving the previous quasipolynomial bound. Their matching-sunflower lemma feeds the gatewise approximation method. These updates strengthen monotone-only lower bounds; they do not imply unrestricted B₂ or PEqualNP bounds.

Reusable proof pattern: approximate every gate's accepted graph family by small partial-certificate families; compress certificates using robust or colourful sunflowers; propagate approximation and contradict promise instances. Track one-sidedness and the monotone basis. The repository's unrestricted B2 and PEqualNP-specific exact synthesis results are not subsumed.

### Read-once and read-k: where intersection one stops

For a monotone Boolean function f depending on every input, Gurvich's criterion says f is read-once iff every minterm S and maxterm T satisfy |S∩T|=1. KLNSW Theorem 1.1 (1993, p. 2) give a combinatorial proof using clutters and blockers; the criterion originates with Gurvich (1977). This is a formula-tree characterization, not a lower bound for circuits with sharing. Repository regional rank arguments use this structural condition, but the signed residual matrix/rank and port/excess consequences require separate proofs.

For positive/unate functions, Golumbic–Mintz–Rotics characterize readability one by a P4-free co-occurrence graph plus normality (every clique is contained in a prime implicant). Given a DNF listing all prime implicants, their 2008 Theorem 1 recognizes/factors in O(n|f|), improving O(n²k); journal pp. 1633–34. The input representation is material: this is not truth-table synthesis or unrestricted circuit minimization. Their cited 2006 result gives read-2k representations for normal functions whose co-occurrence graphs are partial k-trees.

Readability can grow even for structured graph functions. Golumbic–Peled–Rotics (arXiv:math/0610456, Theorems 1.3–1.4) construct bipartite chain graphs on 2n vertices with readability Ω(sqrt(log n/log log n)), while giving O(log n) upper bounds. Corollary 2.6 shows that for each fixed k, sufficiently large general graphs are not read-k. Readability here means maximum variable occurrence in a monotone AND/OR formula representing the graph edge clutter; it is not DAG fan-out.

Elbassioni–Makino–Rauf show that exact-one does not extend naively to read-2: the monotone formula (∧_{i=1}^n (x_i∨y_i)) ∧ (x_1∨…∨x_n) has a minterm and a maxterm intersecting in n variables (Theorem 1, p. 4). For functions whose minterms all have size k, almost all require formula size Ω(n^k/log n), hence readability Ω(n^(k−1)/log n) (Theorem 2). For (p,q)-intersecting monotone DNF with m terms, Theorem 4 constructs an equivalent formula of readability at most (p+q−1)m^(1−1/(q+1)); Theorem 5 gives at most 2k m^(1−1/k) for k-DNF. Lemma 2 proves NP-hardness of read-twice recognition when the input is itself a formula; the authors leave fixed k≥2 recognition from CNF/DNF open. These are formula-representation results, not shared-circuit synthesis.

Repository action: state the read-once assumption wherever |S∩T|=1 is used. A possible transfer question is whether bounded-read representations imply bounded rank/defect for certificate-intersection matrices. No reviewed source proves this; conversion from occurrence to DAG gate count must account for sharing.

### Algebraic degree and affine restrictions

For B2 circuits on Boolean inputs, XOR/NOT/constants are affine over F₂ and AND is multiplication. With A nonlinear AND gates, every output has algebraic-normal-form degree at most A+1: affine operations do not raise degree and each multiplication can raise the degree by at most one in the gate-count induction. Hence multiplicative complexity MC(f) (minimum AND gates over {AND, XOR, 1}) is at least deg(f)−1, also a lower bound on total B2 gate count. This classical inequality is associated with Schnorr's multiplicative-complexity framework. The original LNCS chapter was not available for full mathematical review here; attribution is source-traced, while the induction is directly checkable.

Repository comparison: sat-search/results/protected_hard_incidence_degree/README.md gives degree (3g−1)ℓ for its protected incidence core, then applies the degree-minus-one bound and a surjective affine projection/right inverse. The generic conversion is established; the exact core degree and its integration with elimination appear repository-specific in the reviewed record, with novelty unresolved pending a focused search. Invertible affine changes preserve degree, but restriction to a proper affine subspace can lower it. Any transfer using a surjective affine map/right inverse must spell out the composed function and circuit model.

Carlet–Feukoua–Sălăgean (DCC 2025, Theorems 2, 9, 10) study degree stability under affine-space restrictions. Theorem 2 characterizes codimension-k spaces causing a degree drop by requiring every top-degree monomial to meet one of k selected variables after affine reparameterization. For disjoint monomials their stability parameter is one less than the number of monomials (Theorem 9); symmetric Boolean functions have no degree drop on every hyperplane precisely for even degree 2≤r≤n−2 (Theorem 10). These are restriction results, not circuit lower bounds, but can guide degree-preserving restriction design.

### Formula shrinkage: tree-only theorem

For a De Morgan formula tree F with L leaves, independently retaining each variable with probability p and randomly fixing the others gives expected restricted formula size O(p²L+p√L). This is Tal's Theorem 1.2 (FOCS 2014; ECCC TR14-048 Rev. 1, p. 2); parity shows both terms necessary. It improves Håstad's earlier p²L polylogarithmic term plus p√L and establishes optimal exponent 2. The proof uses spectral/Fourier concentration and formula-size/quantum-query relations. Size is formula leaves, not DAG gates.

The repository's Andreev-projection analysis documents why this does not directly apply to a DAG: restrictions can expose shared subcircuits on many paths, and unsharing can inflate size. Transfer needs a fan-out-sensitive theorem or proved conversion bound; none was found in the reviewed formula papers.

### Barriers: diagnostic, not automatic refutations

Razborov–Rudich's natural-proofs theorem (JCSS 1997, §3) is conditional on strong pseudorandom functions: a property that is constructive, large, and useful against a circuit class cannot establish superpolynomial lower bounds for that class under their cryptographic assumption. Definitions and size conventions must match. This does not automatically rule out finite exact certificates, non-natural arguments, or specialized statements.

Aaronson–Wigderson's algebrization framework (ECCC TR08-005, §§1–3; STOC 2008 / ToCT 2009) strengthens relativization by allowing oracle access to low-degree extensions. It identifies a methodological limitation on known relativizing/arithmetizing approaches, not an unconditional impossibility theorem for a particular circuit proof. Baker–Gill–Solovay's oracle results motivate relativization; that source was not full-text reviewed in this batch. Do not infer a barrier merely from use of degree or finite computation.

### Batch-two prior-art and research implications

| Repository thread | Closest established result | Assessment |
|---|---|---|
| Read-once regional certificates | Gurvich exact minterm/maxterm intersection-one criterion | Structural hypothesis is established. Signed residual-rank and regional port/excess implications are not implied; novelty unresolved. |
| Bounded occurrence/read-k | Readability bounds; intersecting-DNF constructions; formula-input read-2 recognition hardness | Formula occurrence differs from circuit fan-out. Seek a rank/defect theorem under explicit read-k assumptions. |
| Protected incidence degree | Standard MC(f)≥deg(f)−1 and affine degree-stability literature | Generic conversion is known; exact degree formula and elimination use need separate classification. Arbitrary restrictions can destroy degree. |
| Low-excess/shared circuits | Tal formula shrinkage | Tree theorem cannot be imported without charging for DAG unsharing. |
| Explicit monotone lower bounds | Robust-sunflower and colourful-sunflower/lifting results through CCC 2025 | Stronger in monotone models only; no subsumption of general B2 or PEqualNP-specific bounds. |
| Barrier screening | Natural proofs and algebrization | Use as technique diagnostics, not impossibility conclusions. |

Priorities: (1) formalize degree-minus-one for arbitrary shared B2 DAGs; (2) search for degree-stable affine parameterizations of protected cores; (3) test sharp read-k rank/defect bounds; (4) derive shrinkage for bounded-fanout or low-excess DAGs with explicit charging; (5) translate vertex and input-width parameters before comparing monotone bounds. Full-text status, publication history, and classifications are in foundations-batch2.sources.jsonl.



### Gate elimination refinement: convergent rewriting and constructivity

Carmosino–Dang–Jackman, arXiv:2602.17942v1 (submitted 2026-02-20), formalize simplification as term-graph rewriting. Theorem 13 (paper §3, pp. 10–13) establishes convergence for their specified DeMorgan and {AND, XOR, NOT} rewriting systems. Observation 16 (§4, p. 17) shows non-confluence for their proposed U2/B2 simplification systems, arising from divergent handling of negations; read this as a limitation of the formalization/rule systems analyzed, not an impossibility theorem for every possible convergent rewriting system over U2 or B2. Theorem 19 (§5 and Appendix C) gives a deterministic efficient refuter: for any DeMorgan circuit on n inputs with fewer than 3(n−1) binary gates, it finds x with C(x) ≠ XOR_n(x). NOT gates are free, and the 3(n−1) count is binary gates. The proof reuses Schnorr's parity elimination argument; its contribution is a constructive refuter and modular rewrite formalization, not a stronger parity size bound.

The arXiv PDF's front matter contains a placeholder-looking CVIT 2016 proceedings macro and DOI (10.4230/LIPIcs.CVIT.2016.23), inconsistent with the arXiv identifier and submission date. No matching DBLP venue record was verified in this pass. Treat it as an arXiv preprint only; do not cite the displayed CVIT/DOI metadata as a real venue/publication without independent verification. Relevance to repository work: formalize local rewrites with an explicit potential and test confluence in the chosen gate basis. Non-confluence of this system warns against order-independent normal-form assumptions in B2, but does not invalidate a directed, terminating elimination argument such as local bypass_many or a proof tracked by gate-count/excess. The source itself recommends Lean formalization (Research Direction 1, p. 4); no Lean verification is claimed for the paper's system here.
