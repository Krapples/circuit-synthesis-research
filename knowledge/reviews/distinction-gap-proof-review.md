# Independent review of the distinction-gap FPT proof

**Reviewer:** Sol (follow-up verdict, recorded by Luna)
**Verdict:** paper proved, for the written theorem and scope below
**Claim:** [“Certificate reduction for overlapping circuit distinctions”](../../sat-search/NOTES_SYNTHESIS_FOLLOWUP.md#L535), especially the certificate intersection at lines 543–570, representative relocation at lines 572–630, lifting/runtime at lines 632–643, and homogeneous endpoint cases at lines 688–693.

The claim is exact minimum fan-in-two AND/OR synthesis on listed mixed Boolean labels admitting a monotone extension, with arbitrary internal DAG sharing and overlapping distinctions. Its parameter is the actual distinction deficit
\[
\delta=|P||N|-\kappa,
\]
where \(\kappa\) is the minimum coordinate cover of the positive-negative distinction cells. The stated runtime is
\[
2^{O((\delta+1)^4\log(\delta+2))}\,\operatorname{poly}(M,R).
\]

## Proof points reviewed

- **Core gate accounting:** The positive and negative DAG certificates form a connected rooted union. Every nonroot common gate has exactly one common outgoing edge; a nonroot common source contributes excess indegree. The union's cycle rank \(\rho\) therefore bounds the number of nonroot common sources. Since each such source follows a common path to an input sink and every sink is reached from a source, the intersection size is at most \(1+\rho\). The union is a subgraph of the trimmed output cone, so \(\rho\le e=B-m+1\). This is the needed explicit derivation of the core-gate bound, including repeated operand occurrences as parallel edges.
- **Matching, fringe requests, and truncation:** The maximal matching endpoint set \(X\) gives \(x/2\le\delta\le x\). The certificate intersection bound limits exceptional inputs to \(K=x(\delta+1)\). Each exceptional request occupies one marked line, never an unmarked row and an unmarked column together. Retaining up to \(K\) satisfying representatives per request preserves injective realizability: when fewer than \(K\) exist, all original choices remain; otherwise each later requested coordinate still has \(K\) choices. Matching realizes the bounded request multisets on each independent axis. Constant substitutions must occur before relocating inputs; this preserves both polarities of each remaining certificate and the \(B-d\) gate bound.
- **Homogeneous endpoints:** The proof handles \(X=\varnothing\) directly with minimum \(L-1\). For positive-only labels it checks the all-zero row before appending the automatic negative endpoint; for negative-only labels it checks the all-one row before appending the automatic positive endpoint. In feasible cases augmentation preserves the optimum, and \(\delta\) is measured on the augmented table. This avoids assigning the raw homogeneous instance a misleading zero parameter.

## Evidence grade and limits

The paper-proved verdict concerns the written mathematical argument after the core gate-accounting, matching/truncation, and endpoint steps were made explicit. It is not Lean or other formal verification. The Python prototype's checks cover finite instances and do not establish general completeness or runtime. Implementation behavior was not independently audited in this review, and novelty/priority remains unresolved. The result does not transfer to complete truth tables, formula size, a different gate basis, or a different distinction parameter without a separate reduction.
