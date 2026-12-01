# Certificate-intersection rank: prior art and boundary

*Batch 1 · reviewed 2026-11-30*

## Repository target being compared

The local result in [NOTES_PORT_CERTIFICATES.md](../../sat-search/NOTES_PORT_CERTIFICATES.md)
defines, for a compatible complete monotone regional primary set (S), a residual matrix
\(D_{A,B}=1-|A\cap B|\), where rows are projected minterm obligations and columns are projected
minimal zero-certificate obligations. Every port occurrence induces a rectangle; the rectangles
partition the one-cells. Thus matrix rank over a field is a lower bound on the number of local port
occurrences. The note then combines regional port counts with repeated-wire decomposition to infer
the global excess lower bound
\(e\ge\max(k-1,\sum_i p(S_i)-k+1)\). Scope is complete monotone functions. The repository itself
explicitly excludes arbitrary partial labels and NOT-enabled synthesis from this theorem.

See also [NOTES_COMPLETE_FRONTIER.md](../../sat-search/NOTES_COMPLETE_FRONTIER.md): its separate
guarded family constructs a certificate-intersection minor of rank (3e-1), demonstrating that
the universal (2e) conjecture fails. Do not conflate that circuit-specific family with the
regional rectangle-partition bound.

## Established result A: read-once intersection characterization

**Source:** M. Karchmer, N. Linial, I. Newman, M. Saks, A. Wigderson, “Combinatorial
Characterization of Read-Once Formulae,” *Discrete Mathematics* 114(1–3), 275–282 (1993),
DOI [10.1016/0012-365X(93)90372-Z](https://doi.org/10.1016/0012-365X(93)90372-Z).
The authors identify earlier proofs by Gurvich (1977/1982) and Beynon–Paterson (personal
communication, 1990). The paper was presented in the French-Israeli conference lineage (Jerusalem,
1988); the journal publication is 1993. Full-text inspection used the [IAS manuscript PDF](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KLNSW93/paper.pdf),
which is dated April 30, 2002 on its first page; that is the inspected copy date, not the publication
date.

**Precise theorem:** If (f) is monotone and depends on every variable in (X), then (f) has a
read-once AND/OR formula iff every minterm (S\in\operatorname{MIN}(f)) and every maxterm
(T\in\operatorname{MAX}(f)) satisfy \(|S\cap T|=1\). The same characterization is restated in
clutter form: for (C=\operatorname{MIN}(f)), the conditions (C^B\subseteq C^A), (C^B=C^A),
and the stated graph/P4-free conditions are equivalent to read-once-ness (Theorem 2.6).

**Model and proof:** monotone Boolean functions, AND/OR formula trees, leaf count; read-once means
each variable appears once. The proof is structural induction on the root gate and disjoint variable
sets, alongside blocker/antiblocker facts. In the read-once tree, a minterm and maxterm meet at
exactly one variable; conversely the intersection condition reconstructs a read-once decomposition.
This is not a general shared circuit theorem.

**References:** Theorem 1.1 and its antecedents: inspected PDF p.1. Theorem 2.6 and Lemma 3.1:
PDF pp.3–4. The nonmonotone statement is in section 4, PDF p.7, with witness pairs that specify
variables forced to 1 and 0; the available PDF text extraction omits part of the displayed theorem,
so no detailed nonmonotone formula is transcribed here.

## Established result B: rank lower-bounds partition size

For any matrix (M) over a field that is expressed as a sum of (q) matrices each supported on an
all-one rectangle (as a disjoint rectangle partition in the 0/1 case), each rectangle matrix has
rank at most one. Rank subadditivity gives \(\operatorname{rank}(M)\le q\). Applied over
\(\mathbb F_2\) or \(\mathbb F_{101}\), this is the repository's numerical rank lower bound.

This is standard communication-complexity machinery, not a new circuit theorem. Jukna's textbook
*Boolean Function Complexity* (Springer, 2012), chapter 4.1, is cited for the rank/partition fact by
the published IJCAI 2016 paper “Knowledge Compilation Meets Communication Complexity,” Theorem 15.
The latter explicitly states that every disjoint rectangle cover of a Boolean function's
communication matrix has size at least its rank. This cross-check is useful, but the textbook
section itself was not fully reviewed in this batch.

## Comparison and implication

The prior art confirms two ingredients: a canonical exactly-one certificate intersection for
read-once monotone trees, and the generic rank lower bound for rectangle partitions. It does not, in
the reviewed sources, give the repository's particular residual matrix (1-|A\cap B|), the
region-local “one common leaf occurrence” argument for circuits cut at repeated wires, or the
conversion from summed regional port counts to excess reads. Those are repository-specific proof
obligations whose validity is assessed from its own theorem and checks, not established by these
citations.

**Direct research use:** cite KLNSW when motivating the one-intersection tree invariant, and cite
rank/partition as a standard lemma. Focus future novelty review on the exact residual construction,
the repeated-wire regionalization, and its excess accounting. Do not describe the full certificate
port method as new until a broader search of circuit decomposition and communication-complexity
literature is complete.

## Separate classifications

| Item | Mathematical correctness | Publication status | Potential novelty relative to repository |
|---|---|---|---|
| Exactly-one minterm/maxterm intersection iff monotone read-once | Established theorem under its stated monotonicity and dependence assumptions | Published 1993; prior proofs credited | Classical; not novel |
| Rank ≤ number of disjoint all-one rectangles | Elementary rank argument; standard | Textbook result, independently stated in published IJCAI 2016 paper | Classical; not novel |
| Regional residual matrix and port/excess conversion | Repository proof claims it; this literature batch neither reproves nor refutes it | Local note and validation records | Potentially specific; novelty open |
| Guarded rank-tight family (3e-1) | Repository proof/finite regressions as recorded in NOTES_COMPLETE_FRONTIER | Local research result | No prior-art collision found in this narrow batch; novelty open |

## Source and review ledger

- KLNSW: **full-text reviewed** at theorem/proof level. Persistent identifier: DOI above. Pages refer
  to the PDF's printed pagination.
- Jukna: **partial review**. Springer metadata and DOI verified; exact rank lemma cross-checked in
  IJCAI 2016 Theorem 15; do not claim full textbook review.
- Gurvich (1977, 1982): **citation-chain identified only**, not full-text reviewed.
- Historical status at the initial batch: the SEA 2025 citation was not yet identified. A later
  follow-up identified the linked work as Ghosal and Karrenbauer, “Engineering Insights into
  Biclique Partitions and Fractional Binary Ranks of Matrices,” DOI `10.4230/LIPIcs.SEA.2025.18`;
  it is full-text reviewed in `papers/certificates-communication.md` and
  `reviews/regional-port-bound-prior-art.md`. The repository citation label has been corrected.
