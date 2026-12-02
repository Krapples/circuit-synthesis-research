# Binary-encoded 3-SAT circuit lower bound

**Status:** high-priority external prior art; theorem and proof sections reviewed in the arXiv full
text. Preprint publication status. Lean proof is reported by the paper and archived, but was not
rebuilt or independently audited in this review.

## Bibliographic record

Theodoros Yianni and Sahibzada Allahyar, “A $(17/7-o(1))n$ Circuit Lower Bound for Binary-Encoded
3-SAT,” arXiv:2611.30887v1 [cs.CC], submitted 2026-11-23, 23 pages, CC BY 4.0. [arXiv record](https://arxiv.org/abs/2611.30887), [full text](https://arxiv.org/html/2611.30887v1). arXiv lists the DOI as 10.48550/arXiv.2611.30887 (registration pending). No peer-reviewed venue identified at this review.

The associated Lean proof package is cited as Yianni–Allahyar, *The first lower bound improvement on
the unrestricted circuit complexity of 3-SAT. A step towards P ≠ NP*, Zenodo v5, published
2026-11-03, DOI [10.5281/zenodo.23925452](https://doi.org/10.5281/zenodo.23925452). It contains the
paper and packages for the 7/3, 12/5, and 17/7 results. The arXiv paper's §8.1 says the graph-model
formalization proves the finite bound and both asymptotic estimates; its disclosed toolchain is
Lean 4.35.0 with fixed Mathlib revision and the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`. Those are source/paper claims, not a fresh build result.

## Exact theorem and model

For each integer $w\ge5$, put $m=2^w-1$. The total function $F_w$ receives exactly $m$ ordered
3-literal clauses over $m$ variables. Each literal field consists of a $w$-bit variable identifier
plus a sign bit; identifier zero makes the entire input invalid/rejected. Variables may be unused;
repeated literals, clauses, and tautologies are permitted. The bit length is $n=3m(w+1)$
(Definitions 2.1–2.3, §2).

The circuit basis $B_2$ allows every Boolean gate of at most two inputs, with unrestricted depth and
sharing. Size counts internal gates, including unary and constant gates; wires and inputs cost zero
(Definition 2.2). Theorem 1.1 / Theorem 8.2 (full text §§1, 8, eqs. (4)–(5)) states, along these
input lengths,

$$
C_{B_2}(F_w)\ge \frac{17}{7}n-O\!\left(\frac{n\log\log n}{\log n}\right).
$$

The same theorem gives another construction with remainder $O(n/\sqrt{\log n})$; this is a
distinct estimate, not an asymptotically smaller error term. A finite inequality holds for
integers $4\le r\le w-1$, $3\le k\le r-2$ satisfying
$2^{k-2}>\log_2(6r(r-1))+r\log_2 3$:

$$
C_{B_2}(F_w)\ge n+\left\lceil\frac{(30r-42(k+1))(m-2^r)-3}{7}\right\rceil.
$$

This is a lower bound for a specified complete binary description function and encoding family,
with bounds along a sparse subsequence of lengths. It is not automatically a lower bound for every
standard encoding or representation of 3-SAT.

## Proof mechanism

The restriction embeds full-degree Boolean test blocks in variable identifiers. Helper clauses force
selected variables false; the remaining positive clauses evaluate a read-once AND/OR composition
of copies of the test. The transfer lemma (Lemma 4.6) says fixing $n-L$ essential bits removes at
least that many gates, so $C_{B_2}(F_w)\ge n-L+C_{B_2}(G)$ (full text §4).

For the restricted function, the paper combines:

- **Robust cofactors:** a $k$-robust block keeps all four cofactors of every input pair distinct
  after restrictions leaving at least $k$ variables. The composition supplies dependence and pair
  distinction conditions (Definitions 5.6–5.7, Lemma 5.8).
- **Algebraic degree:** a Boolean function of degree $D$ over $\mathbb F_2$ needs at least $D-1$
  nonlinear gates in any $B_2$ circuit (Lemma 5.4, derived by reverse substitution in the Boolean
  polynomial ring). Degrees of disjoint-input AND/OR read-once compositions add (Proposition 5.5).
- **Weighted elimination:** classify essential binary gates as parity/XOR-type $X$ or nonlinear
  $A$; define one- and two-level single-successor credits $D,D^*$ and
  $\Psi_2=7X+4A-D-D^*$ (Definitions 4.1, 6.6–6.9). Under pair-cofactor and dependence
  hypotheses, some input restriction decreases the potential by at least 14 (Lemma 7.1). This
  permits arbitrary DAG sharing. Summing over blocks gives
  $\Psi_2\ge14(L-(k+1)B)$ (Theorem 8.1); the degree bound adds $3L-3$ in the conversion to total
  gate count, yielding coefficient $17/7$.

Full degree and robust blocks are established by probabilistic existence (Proposition 5.9) and an
explicit weighted-modular construction (Proposition 5.10). Section 8.1 describes list and graph
circuit formalizations and states that the graph-model theorems cover finite and asymptotic bounds.

## Prior art, limitations, and repository comparison

The paper follows classical gate elimination (Schnorr), explicit lower-bound progress through
Stockmeyer/Paul, Blum, Find et al., Li–Yang, and Mishra–Santhanam, and combines the strong
two-dependence idea of Lachish–Raz with weighted elimination (Zwick; Golovnev–Kulikov–Smal–Tamaki)
and a nonlinear-gate degree bound (Kojevnikov–Kulikov; Schnorr). It cites a previous Yianni–Allahyar
Zenodo version as containing incremental 7/3 and 12/5 results; retain that version as historical
provenance rather than treating it as an independent theorem.

**Repository comparison:** this is unusually close to the research program because it proves an
unrestricted-depth, unrestricted-sharing lower bound for a 3-SAT decision function and formalizes
the gate-elimination argument. Its target is specifically $F_w$, its full $B_2$ basis counts all
unary/constant gates, and it uses a specialized binary encoding. A paper-level reduction to the
repository's marker-coded `PEqualNP.Search.SAT` is recorded in
[`binary-encoded-3sat-review.md`](../reviews/binary-encoded-3sat-review.md#controlled-reduction-to-pequalnp-string-lengths):
it maps to lengths $N=2n+14m$ and has at most $3mw-1+6(w+2)=n+o(n)$ B2 gates of overhead, yielding
$C_{B_2}(PEqualNP.SAT_N)\ge(5/7-o(1))N$ on that sparse sequence. This is a paper-level derivation,
not Lean-checked. Since counted AND/OR/NOT gates are a subset of unit-cost B2 gates, the same lower
bound also holds for the local counted model. The local counted lower bound does not directly imply
a B2 lower bound without a costed simulation of every B2 gate. The reduction does not establish an
all-length result or compare coefficients in the reverse model direction. The paper remains strong
prior art for two-level weighted gate elimination, robust cofactors, degree-based nonlinear gate
accounting, and formalization of a SAT-family lower bound; this should guide and challenge local
recursive-elimination and SAT lower-bound arguments.

**Classifications:** mathematical correctness is “external paper proof reviewed; local reduction
derived on paper, with independent audit/Lean formalization open”; publication is “arXiv/Zenodo
preprint, peer review unverified”; novelty is “established external theorem for its own encoding;
potential new application to the local language, with exact prior art and proof status unresolved.”

## Review ledger

Full text sections reviewed: §1 (Theorem 1.1 and prior-work scope), §2 (encoding/model), §§3–4
(restriction and transfer), §§5–7 (robust blocks, degree, potential, elimination), §8 and §8.1
(finite/asymptotic theorem and Lean scope). Particularly useful exact locations: Theorem 1.1 at
full text lines 46–56; Definitions 2.1–2.3 at 77–87; Lemma 5.4 at 198–211; potential and Lemma 7.1
at 413–518; Theorem 8.1 at 598–630; Theorem 8.2 at 635–685; formalization at 686–693.

Search trail: arXiv title/author query; paper's full text and references; Zenodo DOI/version record
and linked Lean packages; citation follow-up to Schnorr, Zwick, Kojevnikov–Kulikov, and
Golovnev–Kulikov–Smal–Tamaki. No claims from third-party machine-generated reviews were used.
