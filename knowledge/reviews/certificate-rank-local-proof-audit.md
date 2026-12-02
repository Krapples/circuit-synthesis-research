# Local proof audit: certificate-intersection rank and regional ports

*Scope: repository source/proof-obligation scan only; no outside literature conclusions, builds, or edits to source notes.*

## Source map and repository status

The principal mathematical statements are in [`NOTES_PORT_CERTIFICATES.md`](../../sat-search/NOTES_PORT_CERTIFICATES.md#L25) and [`NOTES_COMPLETE_FRONTIER.md`](../../sat-search/NOTES_COMPLETE_FRONTIER.md#L61), with an additional global rank derivation in [`NOTES_SYNTHESIS_FOLLOWUP.md`](../../sat-search/NOTES_SYNTHESIS_FOLLOWUP.md#L732). The executable artifacts are Python reference/checking code, not a Lean formalization: [`port_certificates.py`](../../sat-search/port_certificates.py#L21), [`certificate_rank.py`](../../sat-search/experiments/certificate_rank.py#L12), and [`rank_tight_family.py`](../../sat-search/experiments/rank_tight_family.py#L7). A repository-wide search for Lean declarations named for these rank statements found no corresponding Lean theorem.

The notes state the mathematical arguments as proofs, but do not attach a formal grade to these particular theorems. The recorded evidence is a mixture of proof exposition and finite independent checks. [`verify/AUDIT.md`](../../sat-search/verify/AUDIT.md#L90) explicitly says the rank-tight witness family was independently tested for `e=1..30` and “not proved for general e here” in that audit item; [`NOTES_COMPLETE_FRONTIER.md`](../../sat-search/NOTES_COMPLETE_FRONTIER.md#L91) separately says its guarded construction has explicit minors through `e=12`, minimality checked there, and full truth tables checked at `e=1,2`. This report preserves both statements as recorded and does not reconcile or upgrade them.

## Certificate-intersection matrix and rank/excess statement

**Model and definitions recorded in the notes.** The arguments use a nonconstant, complete, monotone Boolean function, its full family of minterms, and its minimal zero certificates (equivalently, minimal hitting sets of the minterms). In [`NOTES_SYNTHESIS_FOLLOWUP.md`](../../sat-search/NOTES_SYNTHESIS_FOLLOWUP.md#L732), for minterm `S` and zero certificate `T`, the matrix is

```text
H[S,T] = |S ∩ T| − 1.
```

`certificate_rank.intersection_matrix` implements the same entry formula at lines 12–13. The code's `analyze` input checks reject empty families, zero masks, or a negative intersection entry (lines 73–80), and computes modular rank over 2 and 101 (lines 81–88). Those checks do not themselves validate that caller-supplied rows are the complete minimal certificate families; caller provenance matters.

**General stated bound.** [`NOTES_SYNTHESIS_FOLLOWUP.md`](../../sat-search/NOTES_SYNTHESIS_FOLLOWUP.md#L737) gives the rank decomposition over a certificate-intersection DAG: common gates have one common outgoing operand edge; common input sinks count as vertices minus edges; vertex/edge incidence outer products yield

```text
H = Σ_v (a_v b_vᵀ − Σ_{ell reads v} a_ell b_ellᵀ).
```

A repeated wire with `d` readers contributes rank at most `d+1`. With `r` repeated wires and excess `e = Σ(d−1)`, the note derives `rank(H) ≤ e+2r ≤ 3e`; it also states `max H ≤ r`. It then uses the first repeated wire in output-to-input topological order: its local contribution cannot be negative; when it has two readers this saves one rank, and when it has more readers `r ≤ e−1`. The stated conclusion is `rank(H) ≤ 3e−1` for `e>0` (lines 753–761). The local rank implementation uses the consequence `e ≥ ceil(rank(H)/3)` (with its integer expression `(rank+3)//3` in `certificate_rank.py:81–84`); it also separately lower-bounds excess by maximum matrix entry and an additional one-share-support condition.

**Regional port theorem.** [`NOTES_PORT_CERTIFICATES.md`](../../sat-search/NOTES_PORT_CERTIFICATES.md#L27) cuts repeated wires into terminal occurrences so each region is a tree; each primary is owned by the region reached before crossing a repeated wire. Completeness and monotonicity are used to identify a positive certificate's primary projection with the corresponding minterm restriction and likewise use minimal zero certificates. For fixed primary set `S`, the note projects certificates onto `S`; a projected positive/negative pair sharing at least two primaries makes that region impossible (lines 33–46). For a compatible `S`, it defines residual `D[A,B]=1−|A∩B|`.

Each incoming port occurrence gives an all-one rectangle of `D`'s one-cells, and these rectangles partition the one-cells. Since each rectangle indicator has rank at most one over any field, the note concludes that matrix rank lower-bounds the number of incoming port occurrences; a clique in the cell-conflict graph is another lower bound, and an exact partition search can give a stronger one (lines 43–54). The implementation constructs projected residual matrices, returns `None` on negative cells, and removes duplicate/all-zero rows and columns in `port_certificates.py:36–51`; computes field rank at lines 54–68; and selects rank, clique, or exact partition bounds in lines 181–199. Exact partition has limits (8 rows/columns, 32 one-cells, state cap) and returns `None` beyond the cap (`port_certificates.py:117–177`).

For a circuit with `r` repeated wires and `e=B−m+1` excess reads, the `r+1` regions have `e+r` port occurrences in total. Empty-primary regions require at least one port each. Thus, if there are `k` nonempty primary regions, the note states

```text
e ≥ max(k−1, Σ_i p(S_i) − k + 1),
```

where each `p(S_i)` is a regional port lower bound (`NOTES_PORT_CERTIFICATES.md:56–60`). Regional bounds combine by maximum within one target layout; the ordered partition DP handles the sum across selected regions. The note explicitly restricts the theorem to complete monotone certificate families and excludes partial-function and NOT-enabled synthesis (`NOTES_PORT_CERTIFICATES.md:62–65`).

## Guarded rank-tight family

[`NOTES_COMPLETE_FRONTIER.md`](../../sat-search/NOTES_COMPLETE_FRONTIER.md#L61) defines `W(v)=b∨(a∧(c∨v))` with a fresh input triple per use. For excess parameter `e≥1`, it uses an inner wrapper chain, one outer wrapper per chain terminal, an extra wrapper for the top terminal, and an output OR/AND composition. The note states: `6e+1` essential inputs; `7e` binary gates; two readers per chain terminal; private bypass/witness terms establish essentiality (lines 63–69).

The positive and negative certificate choices are described at lines 70–81. Their membership matrices are triangular by depth, with identity blocks of orders two and three. Each binary repeated wire contributes a block with ones at `(chain,direct)` and `(direct,chain)`, and `−1` at `(both,both)`, invertible modulo two. The selected minor is said to be a product of the triangular matrices and these full-rank blocks, of rank `3e−1`; applying the general `3e−1` bound forces at least `e` excess reads, which together with the construction gives an exact `7e`-gate optimum (lines 83–93).

The executable construction is `guarded_family(excess)` in `rank_tight_family.py:7–72`. `verify_minor` evaluates certificate candidates on the generated circuit, checks positive/negative status and minimality by testing removal of every listed bit, checks exactly `7e` gates and essential-input witnesses, and computes rank over GF(2), asserting `3e−1` (`rank_tight_family.py:75–100`). `certificate_rank_check.py:59–66` records the regression cases `e=(1,2,3,5,8,12)` for the minor and full certificate-derived gate count only at `e=(1,2)`. These are code checks; they do not establish the construction symbolically for all `e`.

## Regional aggregation checks and evidence as recorded

`port_certificates_check.py` contains an independent reference rectangle-partition enumerator and exhaustive comparison on all 512 binary 3×3 matrices; it also tests known rank/clique/partition separations (`lines 36–55, 120–142`). The circuit test checks local bounds against concrete region port counts and the global excess inequality (`lines 153–221`). The topic note reports 397 concrete circuits, 1,097 primary regions, 25,421 certificate pairs, and checks of the common-port count, lower bounds, and excess inequality (`NOTES_PORT_CERTIFICATES.md:82–89`). Its listed SAT/RUP exclusions and benchmark numbers are solver evidence for the exact logged instances; they are not the proof of the general rank theorem.

The later provider-compatible refinements retain full certificate identities and test provider support eligibility, matching, forced consistency and exact partition; the note describes them at `NOTES_PORT_CERTIFICATES.md:198–255`. They are additional implementation constraints, not needed for the basic rank-to-port theorem summarized above.

## Explicit unproved or unverified obligations

- The rank and regional-port arguments are not found as Lean declarations in the repository; no kernel-checked proof artifact for these claims was located.
- The repository notes give proof prose for the `rank(H)≤3e−1` lemma, but this audit did not independently reconstruct every cancellation/rank step. In particular, the “first repeated wire” improvement and its two-reader / more-than-two-reader case split remain proof obligations for an independent mathematical checker.
- The rank-tight `3e−1` construction's all-`e` certificate minimality and matrix-factorization argument are described in notes; the code checks only its stated finite parameter sets. The audit did not prove the induction.
- Regional port aggregation depends on the tree-region cut and the claim that each port occurrence induces a rectangle partition of the residual one-cells. The notes state the proof; this audit did not formalize the occurrence-to-rectangle assignment or the total `e+r` port count in Lean.
- Completeness and monotonicity are essential assumptions. The note supplies a two-primary partial-label counterexample (`NOTES_PORT_CERTIFICATES.md:62–65`); no transfer to partial functions, NOT-enabled models, or arbitrary gate bases is established here.
- Finite-field ranks are used as lower bounds on rational rank, and rectangle rank is over any field. The source note's argument is that a nonzero finite-field minor is a nonzero integer minor (`NOTES_SYNTHESIS_FOLLOWUP.md:759–761`). This audit records that claim and did not independently verify its implementation in all matrix-size cases.
