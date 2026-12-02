# Read-once/read-ᵏ model-transfer audit

**Scope:** read-once and bounded-occurrence Boolean functions/formulae, semantic read-ᵏ monotone DAG circuits, and possible transfer to repository sharing excess and certificate-intersection bounds. Primary sections in the existing read-ᵏ / certificate literature notes were checked; this audit focuses on the exact model boundaries and a concrete non-transfer witness.

## Verdict

“Read-ᵏ” names several different restrictions. None of the reviewed read-ᵏ results gives a theorem parameterized by the repository’s excess (e=B-m+1), nor one proving the regional certificate-port rank inequality. The exact overlap is at the **read-once, complete, monotone formula** endpoint: minterm–maxterm intersection-one is an established characterization and is the tree-level invariant behind the local region argument. The local theorem adds projected certificates, explicit port leaves, residual-matrix partitions and global aggregation across a shared DAG; those steps are not in the read-once theorem.

In particular, a read-ᵏ formula occurrence bound, Jukna’s semantic shadow-degree read-ᵏ circuit parameter, and DAG repeated-read excess are not interchangeable. There is a direct counterexample to an unqualified numerical conversion from excess to Jukna read-ᵏ: start with g_0 = x AND y, then define g_(i+1) = g_i AND g_i for i = 0,...,q-1, using two input occurrences of the prior signal at each gate. The circuit has m=2, B=q+1, excess e=B-m+1=q, and computes xy by Boolean idempotence. Its arithmetic shadow is the single monomial (xy)^(2^q), so its prime-implicant shadow degree is 2^q. This is a nonminimal redundant DAG (Jukna explicitly allows parallel edges in his circuit model); it establishes that the parameters do not align for arbitrary circuit descriptions. Whether a reduced/minimum excess-e representative has a useful semantic read-k bound is a separate open question.

## Model dictionary

| Name | Object and exact restriction | Typical size measure | Not the same as |
|---|---|---|---|
| Read-once formula | Formula tree; each variable labels at most one leaf (often exactly once for all essential variables) | Leaves, or gates after an explicit fan-in conversion | Circuit DAG with fan-out; number of distinct variables in a shared implementation |
| Read-ᵏ/readability of monotone function | Minimum (k) for an equivalent AND/OR formula in which each variable occurs at most (k) times | Formula leaf occurrences / formula size | Repetition of a signal edge; circuit fan-out |
| Jukna semantic read-ᵏ monotone circuit | Replace OR/AND by (+,	imes); for each prime implicant of the computed monotone (f), its formal polynomial must contain a shadow monomial with exactly that variable support and each exponent (le k). Other monomials may have arbitrary degrees. | DAG gate count, with fan-in two and unrestricted sharing | Formula occurrence read-ᵏ; syntactically multilinear circuit; local DAG excess |
| Syntactically multilinear circuit | At each multiplication gate, its two subcircuits have disjoint variable sets (equivalently, each produced product monomial is multilinear at every gate) | DAG gates | Jukna semantic read-ᵏ, which only restricts selected prime-implicant shadows |
| Repository excess | For connected trimmed fan-in-two single-output circuits on (m) essential inputs and (B) binary gates, (e=B-m+1); repeated wires are cut into port occurrences and regions | Excess / port occurrences; NOTs treated by the selected local basis convention | Variable occurrences in a formula or polynomial degrees in a shadow |

“Semantic” in Jukna’s name does **not** mean that the shadow polynomial is evaluated after Boolean idempotence. The polynomial and exponent vectors are generated syntactically by replacing gates with arithmetic operations; the constraint is tied semantically to the computed function’s prime implicants. The definition requires only one bounded-degree shadow for each prime implicant and does not constrain the degrees of other monomials.

## Established read-once facts

### Minterm–maxterm intersection-one

For a monotone Boolean function (f) depending on every declared variable, Gurvich’s characterization (reproved by Karchmer, Linial, Newman, Saks and Wigderson) states that (f) is read-once iff every minterm (S\in\mathrm{MIN}(f)) and maxterm (T\in\mathrm{MAX}(f)) satisfy

\[
|S\cap T|=1.
\]

The KLNSW manuscript defines monotone formulas as AND/OR trees and formula size as leaf count (p. 1); Theorem 1.1 is on p. 1 and gives the iff condition. Read-once formulas are minimum-leaf formulae for functions depending on all variables. This is a **complete total function** characterization. It is a strong check for the local zero-excess tree case, but it does not apply to arbitrary partial labels or directly to a shared circuit.

The citation chain is Gurvich’s 1977 “Repetition-free Boolean functions” and 1982 follow-up, as credited on p. 1 and cited in KLNSW references. Gurvich’s 1977 original is discoverable at Math-Net, but I did not review its Russian text; the later KLNSW primary statement is full-text reviewed. Elbassioni–Makino–Rauf restate Gurvich’s criterion and give a read-twice example showing the intersection-one condition does not generalize by replacing one with a constant (k>1) (Theorem 1 and example, pp. 3–4 of their manuscript).

### Readability recognition is already hard

Elbassioni, Makino and Rauf define readability as minimum variable occurrence in an equivalent monotone AND/OR formula. They prove it NP-hard to decide whether a given monotone formula represents a read-twice function, and derive (O(n))-factor inapproximability for function readability (abstract and Section 2, pp. 1–4). The result does **not** establish hardness when the function is given in monotone CNF or DNF; that case is left open in their introduction. Their additional polynomial-time upper bounds are for CNF/DNF representation classes with bounded intersections/interval structure. This is semantic function recognition from a formula representation, not simply counting occurrences in the supplied syntax and not arbitrary DAG synthesis.

Golumbic–Mintz–Rotics supply the read-once antecedent algorithmically: cograph recognition plus normality recognizes/factors read-once functions; for normal functions whose associated graph is a partial (k)-tree, they give a polynomially constructible read-(2^k) formula (Discrete Applied Mathematics 154(10), 1465–1477 (2006), abstract and theorem claims). This produces a **formula** with bounded variable repetition under a graph-class hypothesis. It is not an FPT algorithm for minimum shared circuit size parameterized by repository excess.

## Jukna’s monotone DAG read-ᵏ theorems

Jukna defines a monotone Boolean circuit as a fan-in-two DAG over ((\lor,\land)), with constants eliminated and nonconstant output (preprint §3, pp. 4–5). Replace OR by (+), AND by (×); let (B\subseteq\mathbb N^n) be the set of exponent vectors of all generated formal monomials. If (A_f) is the set of lowest-one/minterm vectors, ordinary correctness is characterized by (B\subseteq A_f^\uparrow) and each (a\in A_f) having at least one shadow (b\in B) with support equal to (a). Read-ᵏ adds — for each such (a) — a shadow whose coordinate exponents are at most (k). It leaves other monomials unrestricted (Definition 1, p. 5; source lines 253–263).

Key theorems and scope:

- **Theorem 1 (§4):** the minimum size of a constant-free monotone arithmetic ((+,\times)) circuit for a homogeneous multilinear polynomial with positive coefficients equals the minimum size of a read-1 monotone Boolean circuit for the corresponding monotone function (preprint pp. 6–8; journal version Theorem 1).
- **Theorem 3 (§6):** a multilinear De Morgan circuit computing (f) yields a no-larger read-1 monotone circuit computing the monotone closure (f^\triangledown(x)=\bigvee_{z\le x}f(z)); for monotone (f), the closure is (f) (preprint theorem statement p. 1 and proof section 6).
- **Lemma 9 (§8):** for the “isolated row/column” function on (n\times n) Boolean matrices, (B_1(f)=2^{\Omega(n)}) while (B_2(f)\le 2n^2) (preprint p. 17). Thus allowing just one more degree in the designated shadows can yield an exponential size reduction.

Publication: Stasys Jukna, “Notes on Boolean Read-ᵏ and Multilinear Circuits,” *Discrete Applied Mathematics* 360 (2025), 307–327, DOI [10.1016/j.dam.2024.09.023](https://doi.org/10.1016/j.dam.2024.09.023); preprint ECCC TR22-084 / arXiv:2207.08701 (submitted 2022-07-18). Full text reviewed for Definitions 1, Theorems 1–3, and Lemma 9. This work studies the effect of Boolean multiplicative idempotence relative to arithmetic/tropical computation, not a structural parameterization by fan-out or excess.

## Transfer checks against local certificate/excess claims

The local port proof in `sat-search/NOTES_PORT_CERTIFICATES.md` is scoped to **complete monotone functions and monotone AND/OR circuits**. It cuts repeated source wires, regards each receiving use as a distinct port leaf, and obtains read-once tree regions. For a region primary set (S), it projects global minterms and minimal zero certificates, checks compatibility, and forms residual matrix (D_{A,B}=1-|A\cap B|). Each port occurrence induces one rectangle and the rectangles partition the one-cells; therefore (\operatorname{rank}_{\mathbb F}(D)\le p(S)) for any field. The global conversion uses (r+1) regions and (e+r) total port occurrences, leading to the stated excess inequality and ordered partition DP (local note, “Proof and scope,” pp. 1–2).

The external read-once theorem supplies only the singleton intersection fact within a total monotone tree. The repository’s additional assertions are:

1. globally minimal certificates restricted to a region give the correct regional obligations;
2. compatible positive/negative restrictions have exactly one common tree leaf, which may be a repeated-port occurrence;
3. the corresponding port rectangles partition the residual matrix’s one-cells, including the duplicate-row/column bookkeeping;
4. the sum of port occurrences across regions converts to global excess (e).

Those steps are stated and computationally checked in the repository, but are not consequences of the external read-once characterization alone. The local note itself excludes partial functions and NOT-enabled synthesis; in a partial domain, the labeled positives/negatives need not be the full minimal certificate families. The read-once criterion cannot be applied to such labels unless a completion or certificate-coverage theorem supplies the missing families.

### Why read-ᵏ does not numerically transfer to excess

Readability counts variable leaves in a *tree*. If an equivalent monotone read-ᵏ formula is supplied, its occurrence bound can be used directly as such. But repository excess counts a fan-in-two DAG’s gate/input incidence surplus above a support tree. It is not the number of variable occurrences in the formula obtained by unfolding the DAG, which can be much larger due to repeated sub-DAG use.

Jukna’s read-ᵏ is more different still. Its (k) bounds only the exponent of variables in selected shadow monomials corresponding to prime implicants. A shared gate may be multiplied by itself through a later gate; the formal polynomial then raises exponents even though Boolean idempotence leaves the computed function unchanged. For example, repeated squaring of a monotone signal with (q) extra binary gates can produce an (x^{2^q}) shadow for the function (x), while its circuit excess grows only linearly in (q). This demonstrates no universal identity (k=e) or (k=O(e)) for arbitrary circuit descriptions. To recover a useful theorem one would have to impose reduced/minimum circuit structure and prove an explicit bound on relevant shadow degrees; no reviewed source supplies this for the local model.

Certificate intersection is also not read-ᵏ: the read-once theorem says every complete-function minterm/maxterm pair intersects in one **primary variable**. The local residual-matrix proof interprets the one remaining intersection as a regional primary or a port occurrence, after projection. Jukna’s definition makes no claim about certificate-intersection matrices, rectangle partitions, ranks, ports, or DAG excess. No reviewed read-ᵏ paper subsumes or contradicts the local regional bound.

## Actionable opportunities

- For the zero-excess layer, reuse the minterm–maxterm intersection-one theorem as an independent necessary/sufficient recognition check, with full monotone certificates and all support variables verified.
- Audit the regional proof as a four-lemma chain above. In particular, formally prove projected certificates induce a unique shared leaf occurrence and that every one-cell is covered exactly once; then separately prove the port-to-excess aggregation.
- Avoid replacing the region matrix rank with a formula-readability bound unless a constructive mapping converts each region’s ported cotree into a bounded-read formula preserving the same certificate projections.
- A promising bridge question is whether a **reduced minimum** monotone circuit of excess (e) admits a representation of its prime-implicant shadows with degree (k\le h(e)). Repeated squaring blocks this for arbitrary DAGs, so any conjecture must state a reduction rule excluding idempotent redundant reconvergence and test small counterexamples.
- Readability hardness cautions that semantic read-2 recognition can be hard even with a monotone formula input. Do not assume bounded-read preprocessing is polynomial merely because the zero-excess read-once case has cograph algorithms.

## Classifications

| Claim | Mathematical status | Publication status | Relation to local results |
|---|---|---|---|
| Minterm/maxterm intersection-one iff read-once for complete monotone (f) | Established, primary theorem full text reviewed | Published 1993; Gurvich antecedent 1977/1982 | Zero-excess tree characterization; not shared DAG theorem |
| Read-twice function recognition from monotone formula is NP-hard | Established statement reviewed; proof not independently reconstructed | Published JCO 2011 | Recognition/readability complexity, not bounded excess minimization |
| Jukna read-ᵏ shadow-degree results | Established theorem statements full text reviewed | Published DAM 2025; ECCC/arXiv precursor | Semantic algebraic parameter; no port/excess conversion |
| Cograph/partial-(k)-tree read-once/read-(2^k) factoring | Published theorem/abstract claims reviewed; detailed full proof not re-audited here | Published DAM 2006 | Formula construction under a graph-class condition, not circuit-excess FPT |
| Regional certificate-port rank/excess bound | Internal proof claim, with independent finite checks documented locally | Unpublished internal research | Related read-once atom but its projection, port partition and global sum remain repository-specific |

No reviewed theorem yields a transfer from formula readability or semantic shadow degree to local excess or regional certificate-intersection rank. Novelty of the local result therefore remains unresolved; the read-once ingredient is established and should be cited as such.

## Primary sources and local records

- Karchmer, Linial, Newman, Saks & Wigderson, “Combinatorial Characterization of Read-Once Formulae,” *Discrete Mathematics* 114(1–3), 275–282 (1993), DOI [10.1016/0012-365X(93)90372-Z](https://doi.org/10.1016/0012-365X(93)90372-Z). Full manuscript, Theorem 1.1 p. 1: [PDF](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KLNSW93/paper.pdf).
- Elbassioni, Makino & Rauf, “On the Readability of Monotone Boolean Formulae,” *Journal of Combinatorial Optimization* 22(3), 293–304 (2011), DOI [10.1007/s10878-009-9283-0](https://doi.org/10.1007/s10878-009-9283-0). Full author manuscript: [PDF](https://imranrauf.wordpress.com/wp-content/uploads/2011/12/cocoon09.pdf).
- Jukna, “Notes on Boolean Read-ᵏ and Multilinear Circuits,” *Discrete Applied Mathematics* 360 (2025), 307–327, DOI [10.1016/j.dam.2024.09.023](https://doi.org/10.1016/j.dam.2024.09.023), arXiv:2207.08701, ECCC TR22-084. Full preprint: [PDF](https://web.vu.lt/mif/s.jukna/ftp/readk-submit.pdf).
- Golumbic, Mintz & Rotics, “Factoring and Recognition of Read-Once Functions using Cographs and Normality and the Readability of Functions Associated with Partial (k)-Trees,” *Discrete Applied Mathematics* 154(10), 1465–1477 (2006), DOI [10.1016/j.dam.2005.09.016](https://doi.org/10.1016/j.dam.2005.09.016). [Publisher page](https://www.sciencedirect.com/science/article/pii/S0166218X06000072).
- Local definitions/results: `knowledge/papers/monotone-readk-literature.md`; `knowledge/papers/certificates-communication.md`; `knowledge/reviews/regional-port-bound-prior-art.md`; `sat-search/NOTES_PORT_CERTIFICATES.md`.
