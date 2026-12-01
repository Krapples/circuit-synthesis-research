# Certificate-intersection theorem: second-pass equivalence search

**Audit date:** 2026-12-01. **Scope:** search for equivalent formulations of the local monotone certificate-intersection rank/port theorem, focusing on minterm/maxterm relations, DAG-like KW games, rectangle decompositions, and excess. This is a targeted citation/equivalence pass; it is not an independent proof audit. It adds one highly relevant circuit-size characterization to the existing prior-art record.

## A directly relevant result that should be kept in the comparison

Dmitry Sokolov, “Dag-Like Communication and Its Applications,” *Computer Science—Theory and Applications: 12th International Computer Science Symposium in Russia (CSR 2017)*, LNCS 10304, pp. 294–307 (Springer, 2017), DOI [10.1007/978-3-319-58747-9_26](https://doi.org/10.1007/978-3-319-58747-9_26). A full version is [ECCC TR16-202, revision 1](https://eccc.weizmann.ac.il/report/2016/202/revision/1/download/), dated 2017-05-03. The full theorem and definitions were reviewed, especially §§2–3, Theorem 3.2 (PDF pp. 4, 8–9).

Sokolov defines a Boolean communication game on a DAG (H), with each vertex associated to its “valid-input” rectangle (R_h\subseteq U\times V). The root rectangle is all (U\times V); at a non-leaf, (R_h\subseteq R_{h'}\cup R_{h''}) for its children; every input pair has a path to a leaf labeled with a correct output (Definition 2.1, Remark 2.1, PDF p. 4). The game size is (|H|), the number of vertices.

For the ordinary Bit relation of an arbitrary Boolean function, Theorem 3.2 says a Boolean communication game of size (S) exists iff a circuit of size (O(S)) exists. For the monotone relation (mathrm{MonBit}_f), the theorem gives the exact same-size correspondence: a Boolean communication game of size (S) iff a monotone circuit for (f) of size (S) exists (PDF pp. 8–9). Here (mathrm{MonBit}_f) takes (x\in f^{-1}(1)), (y\in f^{-1}(0)), and asks for (i) with (x_i=1,y_i=0). The source notes that the construction reverses circuit edges and uses each gate's computed subfunction to define the valid rectangle. This is a real DAG-size characterization, unlike the classic *tree protocol* KW depth/formula theorem.

**Novelty consequence:** the broad claim “there is no KW correspondence for shared circuit size” would be false. Monotone circuit size already has a dag-like communication characterization. Local work should be described as a proposed *rank/excess lower-bound method within the monotone-circuit setting*, and compared to the exact DAG-protocol model.

## Why the DAG-KW theorem does not subsume the local rank/excess claim by itself

The local notes fix a complete monotone Boolean function and a fan-in-two monotone AND/OR DAG. If (m) is its number of essential inputs and (B) its binary-gate count, the local excess is (e=B-m+1). Cutting every repeated source wire at each reader creates read-once tree regions, with port occurrences standing for shared internal wires. For a fixed region-primary set (S), projected global minterms and minimal zero certificates form a compatible pair family; the local matrix is (D_{A,B}=1-|A\cap B|). In the compatible case, each port occurrence is assigned a disjoint all-one rectangle of the one-cells, so the local proof gets
\[
\operatorname{rank}(D)\le p(S),
\]
where (p(S)) is the number of incoming port occurrences. A separate regional aggregation is needed to convert the port costs to (e\ge\max(k-1,\sum_i p(S_i)-k+1)). See [`regional-port-bound-prior-art.md`](regional-port-bound-prior-art.md) and the direct local proof inventory in [`certificate-rank-local-proof-audit.md`](certificate-rank-local-proof-audit.md).

Sokolov's theorem is existential and representation-level: it equates *minimum monotone circuit size* with *minimum DAG-game vertices*. It does not state the particular residual matrix (D), a rank bound in terms of the number of cut ports, a way to associate its rectangles to every shared-wire occurrence, or a relation between those local port counts and (B-m+1). The two arguments may be composable, but a composition would have to prove that the circuit-to-game map respects the chosen region cut and that game-vertex/rectangle costs are bounded by the local excess, with repeated gates, source nodes, and output conventions accounted for. No such derivation was found in the reviewed source.

There is a nearby but different equivalence too: Karchmer–Wigderson's classic MonBit *tree protocol* captures monotone circuit depth (and formula size via tree size), not circuit DAG size. The dag-like extension is the correct citation when discussing gate-count/sharing. Neither communication theorem alone proves the local (3e-1) rank statement.

## Alternative formulations checked

| Candidate formulation | Established correspondence | Remaining mismatch to local statement |
|---|---|---|
| Gurvich / read-once minterm–maxterm intersection | KLN+W (1993), Theorem 1.1: for a complete monotone function depending on all variables, read-once iff each minterm and maxterm intersect in exactly one variable. Full text reviewed in the existing audit. | Applies to a whole read-once formula/tree; no projected certificate matrix, shared-DAG ports, or global excess aggregation. Gurvich's original Russian 1977 paper remains unread. |
| Karchmer–Wigderson MonBit tree protocol | Circuit depth equals deterministic communication complexity; unrolling gives formula/tree protocols and leaf-size measures. | Tree protocols duplicate shared subcomputations; the size-level relation for DAG circuits requires the dag-like game, not just the classic depth theorem. |
| Sokolov dag-like MonBit protocol | Theorem 3.2 exactly equates monotone circuit size with Boolean-game DAG vertex count (within its stated model/cost convention). | The theorem does not introduce local region cuts, residual (1-|A\cap B|), finite-field rank, or a (B-m+1) excess parameter. No direct rank-to-excess corollary is stated. |
| Rectangle cover/partition and rank | A disjoint all-one rectangle partition into (p) rectangles gives matrix rank at most (p) over any field; fractional LP relaxations give other lower bounds on integral partition/cover costs. | The certificate-port proof supplies a special rectangle partition induced by one read-once region. A general DAG-KW protocol may cover/overlap rectangles and has gate vertices not counted by the local port partition; preserving the exact local partition invariant is an extra obligation. |
| Signed or nonnegative matrix decompositions | Reviewed matrix literature distinguishes real rank, nonnegative rank, Boolean/binary rank, and fractional cover/partition values. | Signed factorizations can cancel and are not allocations of one disjoint rectangle per physical port. No reviewed decomposition gives the local `3e−1` inequality under its graph assumptions. |
| Circuit cycle rank / feedback-edge set | The local graph audit proves (e=B-m+1) equals undirected multigraph cycle rank under the connected, trimmed, fan-in-two graph convention; treewidth is at most (e+1). | Standard feedback-edge/treewidth identities constrain graph topology, not certificate-pair matrices or a KW protocol's rectangle cost. DAG directed cycle rank is not this parameter. |

## Local correctness and novelty status

- **Established external mathematics:** read-once singleton intersection; classical KW depth/formula correspondence; Sokolov's monotone DAG-KW/circuit-size correspondence; rank (le) disjoint rectangle partition; local graph excess/cycle-rank identity under the audited graph convention.
- **Potentially new application/extension:** projecting full minterm/maxterm certificate pairs onto each repeated-wire region and converting their induced rectangle partition rank into a bound on DAG excess.
- **Correctness status:** the local port/rank/excess chain remains an internal proof claim with proof prose and recorded finite checks; the audits found no corresponding Lean theorem and did not independently reconstruct the all-symbolic proof.
- **Sharpness status:** the guarded (6e+1)-input, (7e)-gate family and rank (3e-1) are locally recorded and finite-checked at stated values, but all-(e) symbolic minimality and prior-art equivalence remain open. Exact KW DAG-size equivalence does not by itself validate this family or show its matrix rank is extremal.
- **Novelty status:** unresolved. The search did not find a source stating the same residual matrix plus excess conclusion; this bounded no-hit is not evidence of originality. The DAG-KW equivalence narrows the right framing and may enable a future derivation or counterexample.

## Search trail and next mathematical test

Search variants used: “minterm/maxterm intersection matrix rank,” “certificate intersection rank monotone circuit,” “rectangle/biclique partition circuit size,” “KW DAG communication size,” “monotone circuit DAG protocol,” “feedback edge/cycle rank certificate overlap,” and citations from KLN+W 1993, KW 1990, Sokolov CSR 2017/ECCC TR16-202, Nisan–Wigderson 1995, Watts 2006, and SEA 2025 fractional biclique work. The Sokolov full version establishes the closest missing circuit-size representation result; no exact source for the local matrix/excess inequality appeared in this targeted pass.

The most useful follow-up is to formalize the local construction as a restricted DAG-like MonBit game: state which vertices are circuit gates, which correspond to cut ports, and how the residual one-cell rectangles are traversed or covered. Then ask whether a generic DAG-game lower bound on vertices yields (e\ge\lceil\operatorname{rank}(D)/3\rceil), or whether the local proof needs extra gate ordering/first-repeated-wire structure. This will distinguish a new local invariant from a standard DAG-KW consequence and may expose a smaller counterexample before a broader proof effort.

## Sources

Source metadata and review level are in [the JSONL sidecar](certificate-intersection-second-pass.sources.jsonl). The external proof was read from the full ECCC PDF, including Theorem 3.2 and its construction; venue metadata was cross-checked against the CSR 2017 record/DBLP. Existing source records for Gurvich/KLN+W, KW, rank/rectangle, and biclique results remain linked through the regional port review rather than duplicated here.
