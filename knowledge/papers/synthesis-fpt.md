# Circuit synthesis, MCSP, parameterization, and sharing

*Research review: 2026-12-01. Scope: exact synthesis and minimization, completeness/partial promises,
low-excess sharing, cofactor/frontier algorithms, multi-output synthesis.*

## Executive synthesis

The repository's complete-frontier note claims a constructive, parameterized exact decision
procedure for explicitly given **complete** truth tables with all declared inputs essential,
parameterized by gate excess above the read-once support floor (plus counted NOTs in its signed
variant). Its key resource is bounded repeated-wire structure, and the input table length (L=2^m)
is the polynomial base. The claimed bound (g(s)L^{O(1)}) has an exponent independent of excess (s).
A repository-only implementation audit identifies an unresolved runtime bridge: the code iterates
over subsets of unused primaries at up to O(s) repeated-provider stages, a raw factor as large as
L^{O(s)}; the reviewed note/code does not show why pruning or memoization reduces that to a fixed
polynomial exponent. This does not refute a separate abstract FPT argument, but the implementation
and proof sketch do not yet establish that runtime bound in the reviewed artifacts. The local
correctness/evidence grade is unchanged; parameterized runtime and circuit-to-state completeness are
critical open obligations. No reviewed published source gives the same fully specified claim, so
novelty remains open rather than established by a negative search.

Partial specifications are a different complexity regime. The repository proves a reduction showing
arbitrary partial monotone synthesis is NP-hard even with zero sharing and all inputs mandatory
(hence para-NP-hard in its sharing allowance), using an adaptation of Pitt–Valiant's read-once
formula colorability argument. Published work independently establishes strong hardness for partial
truth-table minimization, including ETH-based subquasipolynomial lower bounds even for deciding
monotone read-once formula consistency. This strongly supports the boundary: the complete-table
hypothesis is essential, and an algorithm for complete truth tables cannot be silently generalized
to sparse partial labels.

At low excess, the repository's ladder is an exact finite structural classification (module
contraction, excess 0/1/2, followed by excess 3 ordered quotients) with reported finite corpus
coverage. General literature on MCSP hardness is not a substitute: it studies minimization
complexity across scalable truth tables, often with a different circuit basis or output count. The
distinctive unresolved claim is whether the repository's fixed-excess exhaustive decomposition and
its reconstruction are correct and useful beyond the checked finite scopes.

## Total-gate threshold is a different FPT parameter

For an explicitly supplied complete truth table of length `L=2^n`, the exact decision problem “does a circuit of at most `k` gates compute this function?” is FPT in the **total gate threshold** `k` over a fixed finite fan-in-two basis. First compute essential support: the connected output-cone DAG has `t≤k` gate vertices and `r` distinct primary-input/constant source vertices. It has at most `2t` incoming edge occurrences and at least `t+r−1` by connectivity, so `r≤t+1≤k+1`. The target’s essential support is a subset of those sources, even with fan-out and shared gates. Reject if the target has more than `k+1` essential inputs; otherwise enumerate all ordered `k`-gate topologies on that bounded support and check each against the table in `f(k)·L^{O(1)}` time. This is elementary enumeration, not a claim of practical speed.

This does not imply fixed-parameter tractability in the repository's **excess** `e=B-m+1`: substituting `k=m-1+e` leaves an exponent depending on `m`. The support test only bounds the number of inputs when total size is small. It does not eliminate unknown-topology complexity when the read-once baseline grows. See the [Luna exact-synthesis parameterization review](../reviews/exact-synthesis-parameter-priorart-luna-followup.md) for algorithm counts and adjacent literature boundaries.

## Pinned repository models and claims

### Complete-frontier FPT

The local note [NOTES_COMPLETE_FRONTIER.md](../../sat-search/NOTES_COMPLETE_FRONTIER.md) defines a
complete truth table (f:{0,1}^m\to{0,1}), nonconstant with every declared input essential.
Circuits are fan-in-two AND/OR, with optional NOT. The monotone cost counts binary gates; the signed
cost counts all gates, including NOT. For connected trimmed circuits with (m) essential inputs,
let (e=B-m+1) be excess reads (binary-gate count (B)); with (q) NOTs the signed total is
(m-1+e+q).

Cut every repeated wire into a provider feeding port occurrences. The induced regions are read-once
trees. A frontier tracks processed primaries, residual provider-use multiplicities, reachable
provider patterns, and the target cofactors associated to those patterns. Complete truth-table
semantics let collisions be rejected/merged exactly and give at most two distinct residual
cofactors per old pattern after processing the next private group. For parameter (s), at most
(s) provider bits survive and there are at most (2s) port occurrences; the note claims
(g(s)L^{O(1)}) time, (L=2^m). A direct audit of `complete_frontier.py` finds subset iteration over
unused primaries at each repeated-provider stage, potentially giving L^{O(s)} iterations. No
source proof bounds those loops by f(s)L^c for a fixed c. Treat the note's runtime as a repository
claim awaiting this bridge, not as implementation-verified FPT evidence. This is **not an external
publication located in this review**. The record reports
1,063 complete-function budget checks, 540 direct multislice oracle queries (including counted NOT),
and a small 82-job performance profile; these are finite computational evidence, not a proof of
implementation correctness.

### Low-excess ladder

[NOTES_SIGNED_MODULES.md](../../sat-search/NOTES_SIGNED_MODULES.md) distinguishes: (i) monotone
minimum gates; (ii) free-NOT binary-gate count; and (iii) counted-NOT total. Its module theorem
contracts a raw AND/OR pair module or peels a canalizing input, removing one input and one binary
gate, with the minimum identity Lean-proved for the local model and stated hypotheses. The low-excess
ladder then handles complete fully reduced cores: excess 0 (read-once), excess 1 (one-sharing),
excess 2 (two-sharing), then an excess-3 ordered quotient backend. Fixed-layout solvers are exact
only for their supplied layouts; only the exhaustive solver's stated core/basis/parameter contract
supports unrestricted decisions through excess 3. Reported 106-target data contains exact decisions
for 50 monotone and 58 free-NOT binary minima at excess <=2; the excess-3 search reports 8 further
witnesses per basis and some exclusions, with stated SAT/FPT cross-checks and provisional caveats.
These scopes and grades must accompany every result.

### Partial synthesis hardness already established locally

[NOTES_SYNTHESIS_FOLLOWUP.md](../../sat-search/NOTES_SYNTHESIS_FOLLOWUP.md#hardness-at-zero-sharing)
reduces hypergraph two-colorability to sparse partial monotone synthesis. The constructed partial
table has polynomially many labels on (M) variables, every input mandatory, exact hitting number
\(\kappa=M\), and gate budget (M-1); connectivity forces a read-once formula. A proper
two-coloring gives an OR of two color-class conjunctions, while any satisfying read-once formula
induces a valid coloring. Thus NP-hardness holds at sharing allowance (s=0), ruling out an
FPT-in-(s) algorithm for unrestricted partial monotone inputs unless P=NP. The note also records
that maximum raw distinction-set size at most three does not remove this hardness. This is a local
proof and source comparison, not a claim that the cited Pitt–Valiant paper states this circuit
minimization theorem verbatim. A [repository-only proof-obligation audit](../reviews/partial-monotone-zero-sharing-local-proof-audit.md)
traces the construction, exact hitting number, mandatory-input argument and both directions, while
leaving those argument steps independently unchecked; its finite completion tests do not raise the
proof grade.

## Closest published sources

### 1. Partial-function MCSP hardness and formula depth

**Rahul Ilango**, “Constant Depth Formula and Partial Function Versions of MCSP are Hard.”
*2020 IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS)*, pp. 424–433,
conference paper 2020; DOI [10.1109/FOCS46700.2020.00047](https://doi.org/10.1109/FOCS46700.2020.00047).
Full conference text reviewed at [IEEE FOCS paper PDF](https://ieee-focs.org/FOCS-2020-Papers/pdfs/FOCS2020-SFPLmbQgSLgOwZlanGgzq/962100a424/962100a424.pdf).
Expanded journal version: *SIAM Journal on Computing* 53(6), FOCS20-317–FOCS20-367 (December
2024 issue; published online 2022-08-31; submitted 2020-12-01, accepted 2022-05-18), DOI
[10.1137/20M1383562](https://doi.org/10.1137/20M1383562). Journal metadata and abstract verified;
the mathematical discussion above uses the full FOCS conference text.

**Definitions / theorems reviewed:** MCSP input is a full truth table of length (N=2^n) and a
size threshold. The paper defines partial MCSP by an explicit partial table
\(T\in\{0,1,*\}^N\), asks for any circuit agreeing on defined rows, and studies formula classes.
Theorem 3 (FOCS PDF pp. 426–427) states under ETH there is no deterministic
\(N^{o(\log\log N)}\)-time algorithm for the general-circuit partial MCSP variant; moreover it
rules out such time for deciding whether a partial truth table is computable by a monotone read-once
formula. The proof reduces a (2n\times2n) Bipartite Permutation Independent Set instance and uses
“reverse gate elimination” to recover a canonical OR subcircuit; see pp. 428–430. The theorem is
not an unconditional para-NP-hardness-in-excess statement, and its parameter/encoding are not the
repo's (s=B-m+1).

The paper also proves for every depth (d\ge2) that minimizing depth-(d) formula size from a
truth table is NP-hard under randomized quasipolynomial-time reductions (paper's main result), and
Theorem 2 gives an existential depth hierarchy additive gap
\(L_d(f)-L_{d+1}(f)\ge 2^{\Omega(d^{1/5}n^{1/5})}\) (pp. 425–426). Formula-only restriction is a
stated limitation; it does not establish analogous circuit hierarchy gaps.

**Relation to local work:** strongly complements the repo's sparse partial-label barrier. Its
partial-MCSP theorem applies to general circuits and read-once monotone formulas under ETH, but it
does not imply the repo's stronger parameter-fixed (s=0) reduction or the mandatory-input/exact
hitting-number refinements. It validates reverse gate elimination as a useful structural technique:
eliminate gates under a restriction, then infer a canonical core that every near-optimal original
circuit must contain. Potentially reusable for lower bounds on bounded-excess circuits.

**Partial-to-total formula bridge (follow-up).** Ilango's later MFSP paper gives a sharper tool for
formula questions: for a partial function `γ` and the star-indicator `g*`, its weighted total
extension satisfies `L(Extend[γ,s]) = L(γ)+L(g*)+2s` provided no constant completion agrees with `γ`
and `s >= min{L(γ),L(g*)}` (Lemma 9, full version PDF pp. 7–11). The extension uses `2s` fresh
variables, and the proof depends on De Morgan formula leaf counting and weighted-variable
occurrences. It enables a total-MFSP oracle to recover partial formula complexity, but the
truth-table dimension increases by `2s`; it supplies no gate-count-preserving map to shared DAGs or
the local excess parameter. See the [full second-pass review](../reviews/partial-function-lifting-formula-second-pass.md).

### 2. Multi-output minimization versus single-output MCSP

**Rahul Ilango, Bruno Loff, Igor C. Oliveira**, “NP-Hardness of Circuit Minimization for Multi-Output
Functions.” *35th Computational Complexity Conference (CCC 2020)*, LIPIcs 169, Article 22,
pp. 22:1–22:36, published 2020-07-17; DOI
[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22). [Full text](https://drops.dagstuhl.de/storage/00lipics/lipics-vol169-ccc2020/LIPIcs.CCC.2020.22/LIPIcs.CCC.2020.22.pdf)
reviewed, especially definitions pp. 22:3–22:5 and main result section 4.

**Definition/result:** (f:\{0,1\}^n\to\{0,1\}^m) is represented by the concatenated (m)
truth tables (input size (m2^n)); a circuit computes it when each output component occurs at a
gate or input wire. Multi-MCSP asks whether one circuit of size at most (s) computes all output
bits. Theorem 4 (paper p. 22:6) proves NP-hardness under many-one randomized polynomial-time
reductions. Their framework also proves NP-hardness of Partial-MCSP and discrete complexity over
arbitrary generators (the latter under randomized reductions); the paper notes a simpler
deterministic partial-MCSP proof from prior learning-theory work. Do not confuse this result with
deterministic NP-hardness of single-output total MCSP, which remains open in this paper.

**Relevance:** multi-output Boolean synthesis has global sharing as an objective, so this is directly
relevant to shared-output synthesis but is not a result about repository's exact small truth-table
models or FPT parameter. It warns that a multi-output solver cannot simply solve each output
independently and combine optimum sizes: that loses sharing and misses the problem's hardness.

### 3. NP-hardness for depth-three OR-AND-MOD minimization

**Shuichi Hirahara, Igor C. Oliveira, Rahul Santhanam**, “NP-hardness of Minimum Circuit Size
Problem for OR-AND-MOD Circuits.” CCC 2018, LIPIcs 102, Article 5, pp. 5:1–5:31, published
2018-04-08; DOI [10.4230/LIPIcs.CCC.2018.5](https://doi.org/10.4230/LIPIcs.CCC.2018.5).
[Full text](https://drops.dagstuhl.de/storage/00lipics/lipics-vol102-ccc2018/LIPIcs.CCC.2018.5/LIPIcs.CCC.2018.5.pdf)
reviewed, including theorem and model at pp. 5:2–5:4.

**Theorem 1:** for each (m\ge2), given the truth table of
\(f:\mathbb Z_m^n\to\{0,1\}\), it is NP-hard under deterministic many-one polynomial-time
reductions to determine the smallest top fan-in of an unbounded-fan-in OR∘AND∘MOD\(_m\) circuit
computing (f). Bottom MOD gates test linear equations over (\mathbb Z_m); middle inputs are
Boolean. This is not standard AND/OR/NOT gate count, and domain is (\mathbb Z_m^n), so it does
not transfer directly to the repository's exact AIG synthesis cost.

### 4. MCSP barriers and what they do not say

**Cody D. Murray, R. Ryan Williams**, “On the (Non) NP-Hardness of Computing Circuit Complexity.”
*Theory of Computing* 13(4), Article 4, pp. 1–22, 2017-06-30; DOI
[10.4086/toc.2017.v013a004](https://doi.org/10.4086/toc.2017.v013a004). A preliminary version
appeared at CCC 2015. [Full text](https://www.theoryofcomputing.org/articles/v013a004/v013a004.pdf)
reviewed at theorem/definition level.

For the standard total single-output truth-table MCSP over fan-in-two AND/OR/NOT, this paper proves
MCSP is not NP-hard under sufficiently simple local projections (deterministic
\(O(n^{1/2-\epsilon})\)-time projections; randomized (O(n^{1/5-\epsilon}))-time projections),
and that NP-hardness under logtime-uniform AC\(^0\) reductions would imply strong circuit lower
bounds. NP-hardness under general polynomial-time reductions would imply
EXP \(\ne\) NP\(\cap\)P/poly (and EXP \(\ne\) ZPP). These are barriers for reduction styles,
not evidence that MCSP is not NP-hard, and they do not constrain direct algorithms for small
instances. They make it especially important not to cite “MCSP is NP-hard” without the variant and
reduction notion.

### 5. DNF minimization and its relation to Set Cover

**Eric Allender, Lisa Hellerstein, Paul McCabe, Toniann Pitassi, Michael Saks**, “Minimizing
Disjunctive Normal Form Formulas and AC\(^0\) Circuits Given a Truth Table.” *SIAM Journal on
Computing* 38(1), 63–84, 2008; DOI [10.1137/060664537](https://doi.org/10.1137/060664537).
[Full text](https://www.cs.toronto.edu/~toni/Papers/mindnf.pdf) reviewed at introduction and
reduction setup. It proves Min-DNF NP-complete and hardness of approximation to
\((\log N)^\gamma\) for some constant γ assuming NP is not in quasipolynomial time. The proof
casts DNF terms as a Set Cover family over satisfying rows. This is an important baseline for
partial-table and formula minimization, but DNF term count is not fan-in-two circuit gate count.

### 6. QBF exact resynthesis with multiple outputs and don't-cares

**Franz-Xaver Reichl, Friedrich Slivovsky, Stefan Szeider**, “Circuit Minimization with QBF-Based
Exact Synthesis.” AAAI 2023, 37(4), 4087–4094, published 2023-06-26; DOI
[10.1609/aaai.v37i4.25524](https://doi.org/10.1609/aaai.v37i4.25524). [Full text](https://ojs.aaai.org/index.php/AAAI/article/download/25524/25296)
reviewed (encoding, symmetry, and experimental sections).

This is an optimization method, not a complexity theorem: it formulates minimum subcircuit
resynthesis as QBF, allowing any implementation for multi-output subcircuits and modeling don't
cares implicitly, then repeatedly selects subcircuits and combines exact resynthesis with ABC
optimization. The method can replace outputs by behaviorally equivalent implementations under
the surrounding context, even when the replacement differs on don't-care assignments. It reports
benchmarks from small truth-table tasks through circuits with thousands of gates. It is useful
adjacent prior art for multi-output exact synthesis and contextual completion, but does not give an
FPT bound or certify global optimality of the entire circuit. The source notes QBF can be slower
than SAT on some instances while offering more flexible replacement (Table 1, pp. 4090–4091).

### 7. Foundational learning hardness for read-once formulas

**Leonard Pitt, Leslie G. Valiant**, “Computational Limitations on Learning from Examples.”
*Journal of the ACM* 35(4), 965–984, 1988-10-01; DOI
[10.1145/48014.63140](https://doi.org/10.1145/48014.63140). [Full text](https://www.cis.upenn.edu/~danroth/Teaching/CS446-17/Papers/p965-pitt.pdf)
reviewed for the existence and scope of Lemma 4.2 as cited/adapted by the repo; a full independent
reproof of the learning reduction is out of scope here.

The paper shows that several concept classes, including Boolean formulas in which each variable
occurs at most once, are not distribution-free feasibly learnable unless R=NP (abstract and
Theorem/Lemma 4.2 citation chain). This is learning hardness, not directly circuit-minimization
hardness. The repository follows the structural coloring idea and supplies its own reduction from
hypergraph two-colorability to a sparse partial truth table with exact sharing/hitting conditions.
Treat the circuit claim as the repository adaptation, not a verbatim Pitt–Valiant theorem.

## Scope comparison: when FPT and hardness can coexist

| Dimension | Repository complete-frontier FPT | Published/local partial-function hardness |
|---|---|---|
| Input representation | Full truth table, size (L=2^m) | Sparse list of labeled rows or partial table of length (N) with stars |
| Parameter | Excess reads (s=B-m+1), plus NOT allocation | Gate budget / bounded sharing; hardness can occur at (s=0) |
| Circuit basis | Fan-in-two AND/OR, optionally counted NOT | Depends: general AND/OR/NOT, monotone read-once formula, depth-constant formulas, or OR-AND-MOD |
| Main conclusion | Local note claims exact algorithm (g(s)L^{O(1)}); implementation runtime exponent remains under audit | NP-hardness or ETH time lower bounds under stated reductions |
| Can transfer? | No algorithm for sparse partial labels follows | No contradiction: sparse input is exponentially shorter than full truth table |

The general MCSP verifier has exponential truth-table length in its input arity. Thus a proven
\(g(s)2^{O(m)}\) algorithm may be polynomial in the explicit full-table length even where sparse
partial minimization is NP-hard. The key distinction is the input size and promise semantics, not
simply whether a function is called “complete.”

## Follow-up audit: three parameters, not one “distinction deficit”

The local notes contain **no theorem named “distinction-deficit FPT,”** and a repository-wide
search found no such algorithm or parameter. The phrase currently appears in the knowledge
index/queue and is ambiguous. Keep these quantities separate unless a proved reduction between
them is supplied:

1. **Binary edge/read excess.** For a trimmed connected single-output fan-in-two circuit with
   (m) essential primary inputs and (B) binary gates, (e=B-m+1). In the signed complete-frontier
   model with (q) counted NOTs, total cost is (m-1+e+q). The frontier algorithm is parameterized
   by the allowed overhead (s) (monotone: (e); counted-NOT: (e+q)); its stated bound is
   (g(s)L^{O(1)}), where (L=2^m) is the **explicit complete truth-table length**. It is not
   polynomial in arity (m), and it is not a bound in cofactor diversity alone.
2. **Residual cofactor diversity.** At frontier (X), the state stores provider-use counts and the
   target cofactor for each reachable provider pattern. The proof rejects states with more than
   (2^s) distinct cofactors for fixed (X), while at most (s) provider bits survive and at most
   (2s) port occurrences remain. These are state bounds derived from excess; the note does not
   define an independent “distinction deficit” input parameter or show that diversity alone bounds
   the search.
3. **Affine certificate-space deficit.** In `complete_frontier.py`'s local fixed-row completion,
   with (r) leaves and direction spaces (U_0,V_0) of the prescribed positive and negative
   certificates over GF(2),
   `d = r - 1 - dim(U_0) - dim(V_0)`.
   Cross-intersection-one constraints give the compatibility condition; the algorithm enumerates
   subspaces in a quotient of dimension d, lifts U, derives
   `V = span(U, p_0)^perp`, and checks whether the resulting spaces decompose
   as an exact read-once cotree. The current implementation has a hard search cap
   (`max_deficit` at most 5). Its role is a regional exact completion shortcut for **fixed exact
   certificates**, not a theorem parameterizing arbitrary whole-function circuit synthesis.
   Failure does not exclude partial truth-table or at-most models.

The affine quantity (d), the frontier's number of distinct residual cofactors, and global binary
excess (e) have different definitions, scopes, and algorithms. The 56-region ablation was at
(d=0); it does not establish an FPT theorem in (d). The implementation's finite cap also does
not by itself prove a uniform FPT bound in (d).

### Global subfunction counts are a different invariant

The [equivalent-formulations follow-up](../reviews/distinction-deficit-equivalent-formulations-batch.md)
reviews the classical aggregate (N(f)=\sum_{A\subseteq X}N(f,A)), counting distinct residual
functions over all remaining-variable subsets. Szegedy's 1989 thesis reports Uhlig's theorem
that (N(f)=O(2^m)) implies linear circuit size, with a converse for linear-size circuit
families. This is a linear-size-class characterization: it yields (B=O(m)), not a bound on
the exact excess (e=B-m+1), the local frontier cofactor count, or an FPT synthesis algorithm.
Uhlig's FCT 1991 result, as restated in Jukna V7 §6.6 p.178, gives functions with near-maximal
(3^m) global subfunction count and only about (2m) gates and logarithmic depth; therefore
global subfunction count is not a monotone proxy for circuit cost. Older primary proofs were not
retrieved, so the local record preserves their secondary-source status.

## Closest additional prior art: bounded-fanout extension and read-once factoring

### Simple extensions parameterized by base-circuit structure

**Marco Carmosino, Ngu Dang, Tim Jackman**, “Simple Circuit Extensions for XOR in PTIME,” STACS
2026, LIPIcs 364, Article 23, pp. 23:1–23:20, DOI
[10.4230/LIPIcs.STACS.2026.23](https://doi.org/10.4230/LIPIcs.STACS.2026.23); full version
[arXiv:2511.16903](https://arxiv.org/abs/2511.16903), v1 dated 2025-11-21. **Full text reviewed**
(STACS theorem statements and full arXiv sections, especially pp. 2–4 and 18–27).

Their (f)-Simple Extension Problem takes a full truth table for a total (g) and asks whether it
is a simple extension of a specified base (f_n): (g) is nondegenerate, has exact cost
\(CC(f_n)+m\), and a key assignment to the (m) new variables restricts (g) to (f_n). For
the DeMorgan basis, size counts binary AND/OR gates and NOTs are free; for their Red’kin basis,
NOTs count too. Their main theorem gives polynomial time when (i) (CC(f_n)) is linear, (ii) every
optimal base circuit has constant maximum fan-out, and (iii) normalized optimal base circuits, up
to isomorphism and input permutation, are efficiently enumerable and polynomially many in truth-
table length (2^n) (STACS pp. 23:4–23:5; full version §4). They derive the structure of optimal
extensions by reverse gate elimination. For XOR, a structural theorem for all optimal circuits
supplies the needed enumeration and yields polynomial-time XOR-SEP in both measures.

This is close prior art for **using bounded fan-out and gate-elimination structure to control an
exact truth-table search**, but it is a different decision problem. Its parameters are properties
of the base function's optimum templates, and its input is an extension candidate. It does not
optimize an arbitrary target as a function of (e=B-m+1), residual cofactor diversity, or affine
certificate deficit. Its proof pattern is useful: characterize all optimum base circuits, then show
each extension has a bounded reverse-elimination description. Cite this paper in any novelty claim
about bounded-sharing FPT, and state the model conversion explicitly.

### Read-once/read-k factoring as the zero-excess boundary

**M. Karchmer, N. Linial, I. Newman, M. Saks, A. Wigderson**, “Combinatorial Characterization of
Read-Once Formulae,” *Discrete Mathematics* 114(1–3), 275–282 (1993), DOI
[10.1016/0012-365X(93)90372-Z](https://doi.org/10.1016/0012-365X(93)90372-Z). Metadata and abstract
reviewed; no theorem-level claim beyond read-once characterization is used here.

**Martin C. Golumbic, Aviad Mintz, Udi Rotics**, “Factoring and Recognition of Read-Once Functions
using Cographs and Normality and the Readability of Functions Associated with Partial (k)-Trees,”
*Discrete Applied Mathematics* 154(10), 1465–1477 (2006), DOI
[10.1016/j.dam.2005.09.016](https://doi.org/10.1016/j.dam.2005.09.016). Abstract and theorem summary
reviewed; full proof audit remains open. They give a read-once recognition/factoring method using
cograph recognition plus normality. For normal functions whose associated graph is a partial
(k)-tree, they construct a read-(2^k) formula in polynomial time. This is useful for the local
excess-zero cotree base and graph-structured bounded-read cases, but it uses a function term or
certificate graph, not a shared-circuit gate budget, and does not extend by itself to arbitrary
excess-(e) DAGs.

### Disjoint functional decomposition and multi-output sharing

**Bernd Wurth, Klaus Eckl, Kurt Antreich**, “Functional Multiple-Output Decomposition: Theory and an
Implicit Algorithm,” *Proceedings of the 32nd Design Automation Conference* (DAC 1995), pp. 54–59,
DOI [10.1109/DAC.1995.250063](https://doi.org/10.1109/DAC.1995.250063). **Abstract/metadata-only
review** in this pass. The paper describes implicit enumeration of preferable disjoint-decomposition
functions and identification of common preferable functions across outputs, combining common
subfunction extraction with FPGA technology mapping. It is relevant to cofactor and multi-output
decomposition, but its optimization objective is area-oriented technology mapping, not unrestricted
minimum fan-in-two gate count; no bound transfers to repository sharing excess without a reduction.

## Cross-topic audit: a new binary-encoded 3-SAT lower bound

**Theodoros Yianni and Sahibzada Allahyar**, “A \((17/7-o(1))n\) Circuit Lower Bound for
Binary-Encoded 3-SAT,” arXiv:2611.30887v1 (2026-11-23), [full HTML](https://arxiv.org/html/2611.30887v1).
The paper cites a Zenodo Lean package, DOI
[10.5281/zenodo.23925452](https://doi.org/10.5281/zenodo.23925452) (its cited artifact version is v5,
2026-11-03, under a prior title). **Full paper sections reviewed:** encoding/model (§2), restriction
embedding (§§3–4), robust test and gate-elimination accounting (§§5–7), main theorem (§8), and
formalization/reproducibility (§8.1). It is an arXiv preprint; no peer-reviewed venue was identified.

For each $w\ge5$, set $m=2^w-1$. $F_w$ encodes exactly $m$ ordered 3-literal clauses over
the $m$ available variables. Each literal field is $w$ low-bit-first identifier bits plus one
sign bit, so input length $n=3m(w+1)$; identifier zero is rejected, while unused variables,
repeated literals/clauses, and tautologies are allowed. $F_w$ returns 1 exactly for valid
satisfiable descriptions. The circuit model (B_2) allows every Boolean operation of at most two
inputs, counts every internal gate (including unary and constant gates), and allows unrestricted
depth and sharing (§2, Definitions 2.1–2.2). Theorem 1.1 / Theorem 8.2 states along those lengths
$C_{B_2}(F_w)\ge (17/7)n-O(n\log\log n/\log n)$, with a second construction giving loss
$O(n/\sqrt{\log n})$. Its proof embeds robust full-degree
Boolean tests in variable identifiers, transfers a lower bound through fixing essential description
bits, combines degree-forced nonlinear gates with a weighted potential (parity gate weight 7,
nonlinear gate weight 4, plus reader credits), and proves a 14-unit potential decrease at each
eligible input elimination (§§4–8). The Lean scope described in §8.1 includes an ordered-gate
representation and a general acyclic-graph representation with arbitrary sharing, and reports proofs
of the finite and asymptotic bounds under theorem hypotheses using Lean 4.35.0 and only standard
axioms. This is the authors' formalization report; an independent replay/audit remains open.

**Comparison with local SAT-language bounds:** the result is relevant precedent for the local
SAT-encoding lower-bound program, but it does not presently subsume or strengthen its theorem.
`NOTES_SAT_ENCODING_BOUNDS.md` defines the repository's `PEqualNP.Search.SAT` language using a
different self-delimiting literal/clause encoding: identifier bits are interleaved with marker bits,
and clauses terminate with `[0,0]`. Its reviewed L-clb-041 subfamily at length (4k+2) is one
clause containing repeated copies of a variable with polarities, and its lower bound (5k+1) is in
the counted-AND/OR/NOT model. Yianni–Allahyar instead lower-bound the full (F_w) function for a
fixed number of clauses using a fixed-width field encoding and the more expressive (B_2) basis.
The truth-table functions, input-length sequences, and grammar promises differ. Their coefficients
cannot be compared as a direct strengthening; the $B_2$-to-restricted-basis direction would help
only after an encoding/function reduction with explicit length and circuit-overhead control.

The paper's robust-block S4 condition requires every pair of distinct tested input bits to have
four pairwise-distinct cofactors after specified restrictions. This is a hypothesis used to prove
the paper's eligible-input elimination step. It is distinct from the local frontier's bound on the
number of residual target cofactors at a state, and from the affine completion deficit $d$.

If such a reduction is found, the paper's arbitrary-sharing formalized potential, essential-bit
transfer lemma, and nonlinear-degree charge are candidates for reuse. For now, record it as a
close adjacent primary source and a potentially important technique reference, not as prior art for
the exact same PEqualNP function. See [local encoding review](../../sat-search/NOTES_SAT_ENCODING_BOUNDS.md)
and [local PEqualNP theorem/model map](../../sat-search/NOTES_PEQUALNP_PROOFS.md).

### Prior-art comparison and remaining boundary

- The excess-zero formula case has classical read-once characterizations and polynomial recognition
  given suitable function representations. The local frontier extends the search to arbitrary
  fixed-parameter excess while retaining an explicit truth table as input; read-once work alone does
  not establish this extension.
- The low-excess ladder classifies reduced complete-function cores through excess three in monotone
  and free-NOT binary-cost models, with prototype exhaustiveness checks. This is a fixed-threshold
  classification, neither a uniform algorithm for all (e) nor the same theorem as the
  complete-frontier (g(e)L^{O(1)}) argument.
- Carmosino–Dang–Jackman are direct prior art for bounded-fanout template enumeration, but the
  f-SEP promise is essential. The frontier's state compression instead follows from complete
  cofactors and the number of repeated provider ports.
- No primary source located in this bounded pass states an FPT theorem for general complete
  truth-table AND/OR(/NOT) circuit minimization parameterized by binary excess (e=B-m+1), or by
  the local affine deficit (d). This is a search result, not an originality proof.

## Second-pass parameter-boundary check (2026-12-01)

See the source-grounded review [`distinction-deficit-second-pass.md`](../reviews/distinction-deficit-second-pass.md).
The STACS 2026 simple-extension result of Carmosino–Dang–Jackman is a polynomial-time algorithm
for a promised extension of a fixed XOR base, under hypotheses on enumerating its optimal
circuits and their fan-out. It supplies a useful gate-elimination and read-once grafting method,
but does not establish unrestricted complete-table FPT in local excess. Capelli et al.'s SAT 2026
TDD theorem compiles a supplied bounded-treewidth circuit; the local treewidth bound therefore
applies after a candidate is known and does not solve unknown-topology synthesis. The audited
`complete_frontier.py` subset loops and circuit-to-state completeness argument remain open: the
review does not resolve whether the claimed fixed polynomial exponent in table length holds.

## Novelty and correctness classifications

| Repository result | Classification after this review | Literature relation |
|---|---|---|
| Complete-function excess-parameterized frontier solver | Potentially original algorithm/theorem; correctness locally argued and computationally tested; publication/novelty open | No same result found in the reviewed MCSP/FPT/exact-synthesis sources; related read-once structural decomposition is classical |
| Partial monotone zero-sharing hardness with every input mandatory and exact hitting number | Potentially original reduction refinement; local proof needs independent review | Complements Pitt–Valiant read-once learning hardness and Ilango's partial-MCSP hardness; not stated verbatim in those papers |
| Module pair-contraction and peel identity | New formalization/application candidate; Lean-verified in local model | General restriction/simplification is classical; no direct prior theorem identified in this batch for exact one-gate difference under these hypotheses |
| Excess 0–3 exact ladder | Potentially original finite structural classification / algorithm | General exact synthesis and SAT are established; no matching bounded-excess exhaustive structural algorithm located in this batch |
| Multi-output minimization hardness | Established result in a different general complexity setting | Ilango–Loff–Oliveira, randomized reductions; does not settle local multi-output synthesis cases |
| Partial-function unrestricted hardness | Established broadly, plus stronger local special reduction | Ilango FOCS 2020 ETH result; local exact (s=0) implication needs its own proof |

“No matching result located” is not evidence of originality. Before any novelty claim, search
parameterized graph/DAG algorithms, read-k formula recognition, circuit excess (cyclomatic number),
and older circuit enumeration papers using alternate names such as “size above the read-once
baseline,” “bounded repeated edges,” “sharing number,” and “feedback edge/cycle rank.”

## Actionable mathematical opportunities

1. **State the parameterization as a formal theorem.** Define essential support, graph trimming,
   binary excess, optional NOT cost, complete-table encoding length, and show (e=B-m+1\ge0)
   for connected circuits. The paper-facing theorem should explicitly say FPT in (e) with runtime
   (g(e)\cdot (2^m)^{O(1)}), and separately give the counted-NOT parameter.
2. **Exploit completeness only where used.** Annotate every transition that depends on both selector
   slots being reachable. Design a proof lemma showing why that step fails for stars/partial rows;
   this makes the hardness boundary machine-checkable and prevents unsound partial-target reuse.
3. **Prove a structural kernel.** The frontier bound suggests a kernel with at most (2e) port
   occurrences and (e) surviving provider bits. Is there a canonical quotient of provider DAGs
   whose size is polynomial in the essential support times (h(e))? This could support formal
   verification and cross-check the FPT state bound.
4. **Compare with read-once recognizers.** Karchmer–Linial–Newman–Saks–Wigderson and later cograph
   recognition characterize the (e=0) case. Use their canonical decomposition as the base case,
   then determine whether each unit of excess creates a bounded family of decomposition defects.
5. **Refine partial hardness.** The repository's zero-sharing coloring reduction already survives
   distinction-set size three. Seek the minimum label count, arity, monotonicity, and restriction
   promise needed for hardness, and derive a dichotomy parameterized by both arity and sharing.
6. **Low-excess code audit.** Separate theorem-level enumeration completeness from current prototype
   exactness; prove the excess-three quotient enumeration is exhaustive before using empty results
   as lower bounds. Keep free-NOT binary minima distinct from counted-NOT totals.
7. **Multi-output sharing.** QBF resynthesis suggests local shared-output windows with don't-cares;
   combine with certificate-region or functional-module decomposition only after proving that the
   interface preserves every legal completion. Use one shared circuit optimum, not the sum of
   independent output minima.
8. **Barrier awareness.** Any proposal to prove total single-output MCSP NP-hard should identify its
   reduction type and explain why it does not contradict Murray–Williams/Kabanets–Cai barriers.
   Those barriers do not rule out SAT certificates for finite exact-synthesis instances.

## Open and incompletely reviewed connections

### Added completion and shared-synthesis boundary sources

The [Luna partial-synthesis follow-up](../reviews/partial-synthesis-luna-followup.md) adds two
fixed-order BDD results: Sauerhoff–Wegener prove NP-completeness and strong inapproximability for
completion from compact partial OBDDs; Oliveira et al. give a binate-cover/implicit-enumeration
formulation for exact fixed-order BDD completion. These are BDD node-minimization results, not
shared fan-in-two gate-count or excess results. They sharpen the input-representation warning for
symbolic care sets.

The [shared-synthesis follow-up](../reviews/shared-synthesis-luna-followup.md) records the exact
scope of Bioch's fixed-partition modular decomposition, randomized NP-hardness for general
multi-output circuit minimization, bounded-fanout as an exact-synthesis encoding constraint, and
the separate STACS 2026 FPT theorem for simple extensions of a fixed XOR function. None proves
unrestricted multi-output synthesis FPT in circuit excess; interface width, formula size, and shared
DAG gate count remain different parameters.

The [excess-FPT prior-art follow-up](../reviews/excess-fpt-priorart-luna-followup.md) adds an exact
FPT result for Min-AC parameterized by the number `k` of requested positive monomials. Arpe–Manthey
reduce each variable to its `k`-bit output-incidence type, giving a kernel with at most `2^k`
variable classes and at most `k·2^k` total monomial incidences (ECCC TR06-045 Rev. 1, Theorem 16,
§5, pp. 14–15). This is a valuable semantic-signature compression pattern, but the problem is
AND-only multi-output monomial synthesis; `k` is not the local excess `e=B-m+1`, and the result
does not imply FPT for complete truth-table Boolean circuits.

- “Distinction-deficit FPT” is not a local theorem name. The parameter audit above resolves the
  phrase into distinct cofactor-state, affine-completion, and edge-excess quantities; any future
  use of the phrase must pin one exact parameter and theorem statement.
- Full source review remains needed for module-contraction antecedents, deeper read-k recognition,
  additional functional-decomposition algorithms, graph/DAG excess parameterizations, SAT
  symmetry-breaking papers, proof-logging standards, and Lean circuit-complexity libraries.
- The nearby paper *Enumeration of Minimum Fanout-Free Circuit Structures* is computationally
  relevant but uses formula size (L(f)) and an AIG-like basis; it does not prove a parameterized
  theorem for shared circuits. Review it in the structural-synthesis batch.
- The current subtask has not assessed the newer preprint *The Unit Gap: How Sharing Works in
  Boolean Circuits*; a search result shows it was withdrawn in August 2026. Do not rely on it as
  valid published prior art.

## Search / review ledger

- Queries included: “Boolean circuit minimization fixed parameter tractable parameter excess gates
  above variables,” “FPT minimum circuit size problem truth table parameter,” “partial function
  MCSP hardness,” “MCSP multi-output NP-hardness,” “read-once formula FPT sharing,” and title/author
  citation-chain searches for Ilango; Ilango–Loff–Oliveira; Hirahara–Oliveira–Santhanam;
  Murray–Williams; Allender et al.; Pitt–Valiant; Reichl–Slivovsky–Szeider.
- Full text reviewed: Ilango FOCS 2020; Ilango–Loff–Oliveira CCC 2020; Hirahara–Oliveira–Santhanam
  CCC 2018; Murray–Williams ToC 2017; Allender et al. SIAM J. Comput.; Reichl et al. AAAI 2023.
- Partial scope review: Pitt–Valiant theorem citation/context. Publication metadata verified; the
  local reduction uses a new adaptation and is compared as such.
- Search results/metadata only: arXiv or repository candidates without theorem-level text; excluded
  from the established-results claims.
