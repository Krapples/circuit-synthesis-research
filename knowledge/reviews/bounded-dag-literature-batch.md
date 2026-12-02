# Bounded excess DAGs and formula shrinkage: a transfer lemma

**Review date:** 2026-12-01. **Scope:** whether classical random-restriction shrinkage for formulas gives any quantitative statement for the repository's low-excess shared circuits. The result below is an elementary transfer derived from a cycle-rank bound; it does not establish a native DAG shrinkage exponent.

## Local model

Use the repository convention from `NOTES_COMPLETE_FRONTIER.md` and the circuit-DAG parameter audit: a connected, trimmed, single-output, fan-in-two circuit with $m$ essential primary inputs and $B$ binary gates; repeated operand occurrences are parallel edges; the output has no outgoing edge. Its underlying undirected multigraph has $V=m+B$, $E=2B$, and cycle rank $e=E-V+1=B-m+1$. If unary NOT gates are charged, write $q$ for their number; they do not change the binary cycle rank. Constants and dead nodes are excluded by trimming. Results below require this exact convention or an explicit adjustment.

## Source theorem: Tal's formula shrinkage

Avishay Tal, “Shrinkage of de Morgan Formulae by Spectral Techniques,” FOCS 2014, pp. 551–560, DOI 10.1109/FOCS.2014.65; full ECCC TR14-048 Revision 1. Theorem 1.2 gives, for every Boolean function $f$ and a De Morgan formula of leaf size $L$ computing it,
$$
\mathbb E_{\rho\sim R_p}[L(f|_\rho)] = O(p^2L+p\sqrt L),
$$
where each variable independently remains unset with probability $p$ and otherwise is fixed uniformly to 0 or 1. The theorem is about minimum De Morgan formula leaf-size after restriction. The paper gives parity examples showing both terms are necessary up to constants. Full theorem statement and proof overview were reviewed in the ECCC text; no proof reconstruction was performed here. This improves the earlier Håstad 1998 logarithmic-factor upper bound for the formula model. Neither source directly asserts the same estimate for shared-DAG gate count.

## Derived transfer for an excess-$e$ DAG

**Proposition (formula simulation bound; derived here).** Under the local model above, unfolding a circuit into a formula by copying a gate once for each directed path from that gate to the output yields a De Morgan formula with at most $(m+B+q)2^e$ leaf/gate occurrences up to a fixed convention-dependent constant. In the uncharged-NOT model, omit $q$; free edge complements can be represented in the De Morgan formula without changing the exponential factor.

**Reason.** Every unfolded copy of a vertex corresponds to a directed path from that vertex to the output. In the underlying connected multigraph, the cycle space has dimension $e$. The edge-incidence vectors of simple paths between fixed endpoints lie in one affine coset of that cycle space: the symmetric difference of two such paths is an even subgraph. Hence there are at most $2^e$ distinct paths from any fixed vertex to the output. Summing over the original vertices bounds all copied vertices by $(m+B+q)2^e$. The unfolding is a tree and computes the same function. (A vertex's path may be represented by a different unfolded occurrence for each path.)

Applying Tal's theorem to this formula and using that a formula is itself an admissible DAG gives the following **derived**, not source-stated, inequality for the minimum restricted DAG binary size $D_{\min}$:
$$
\mathbb E_\rho[D_{\min}(f|_\rho)]
\le O\!\left(p^2(m+B+q)2^e+p\sqrt{(m+B+q)2^e}\right).
$$
For free NOTs use $q=0$. Since $B=m-1+e$, this is at most $O(p^2(m+e+q)2^e+p\sqrt{(m+e+q)2^e})$. Formula leaf-size and binary-gate size differ only by the standard fixed binary-tree conversion convention; the displayed $O(\cdot)$ absorbs it.

This closes a narrow transfer gap: formula shrinkage *can* be applied to a fixed excess-$e$ witness after paying an explicit $2^e$ unsharing factor. It does not provide a $p^{\gamma(e)}$ shrinkage theorem whose leading term is the original DAG size $B$, and the additive square-root term remains. It also says nothing directly about the number of excess edges in a minimum circuit for the restricted function; restrictions can lower support and alter the trimmed graph parameter.

## Adjacent models and limits

- Cavalar–Lu's comparator-circuit shrinkage is stronger within its own wire model: pseudorandom restrictions shrink wire complexity, followed by a comparator-specific quadratic gate-versus-wire conversion. A comparator is a bounded-fan-out wire network, not an arbitrary AND/OR DAG. The theorem does not replace the $2^e$ unfolding bound above.
- Formula-aware high-probability shrinkage (Komargodski–Raz–Tal, SIAM J. Comput. 2017, Theorem 4.2) chooses restrictions using a given formula's structure. It remains a formula theorem; the excess-to-formula conversion can be used first, but its guarantee is then in terms of the unfolded size, not the original DAG size.
- Low excess entails underlying undirected cycle rank $e$ and maximum fan-out at most $e+1$ under the local conventions. These facts do not imply pathwidth bounded by $e$ or a formula-size bound independent of $m$.
- The proposition concerns fixed-circuit simulation and restriction. It does not prove the complete-table $g(e)L^{O(1)}$ synthesis algorithm, its state completeness, or any lower bound for that algorithm.

## Repository comparison and research opportunities

The earlier bounded-DAG audit correctly warned that formula size cannot simply be replaced by DAG gate count. The added qualification is that, for this specific edge-excess parameter, one can replace it by an explicit $2^e$ times circuit-size upper bound via cycle-space path counting. This is a proof-derived connection, not evidence of external novelty for the local complete-table frontier algorithm. The formula transfer is probably most useful as a sanity bound or as a route to restriction-based estimates when $e$ is small.

Actionable follow-ups:

1. Check the path-vector argument against multiedges and repeated identical operands; the cycle-space proof handles parallel edges when edges are occurrence-labeled.
2. Seek a sharper formula simulation bound than $2^e(m+B)$, or a native DAG shrinkage theorem that preserves sharing and scales with $B$ rather than its unshared expansion.
3. Determine whether the local cofactor-frontier algorithm can exploit restrictions without paying for a full formula expansion; state any result in terms of $e$, $p$, and the table length separately.
4. Do not use the formula lower-bound consequences as lower bounds on unrestricted shared circuits.

**Classifications:** Tal's theorem is published, source-reviewed mathematical prior art. The transfer proposition is a local derived lemma (not machine-checked in this batch). The repository excess-FPT theorem remains potentially new/unresolved relative to the literature reviewed; no originality claim follows from this bounded search. No Lean proof, code, or test was run.

## Search and review coverage

Search terms included “Boolean circuit excess formula size random restriction,” “cycle rank circuit DAG formula unfolding paths,” “bounded fan-out comparator circuit shrinkage,” and “shrinkage exponent De Morgan formulas.” Tal's ECCC full text, especially Theorem 1.2 and its proof overview, and Håstad's Theorem 7.1 were inspected. The comparator full-text sections and the existing repository's graph-parameter audit were cross-checked. Theorem-level arguments are cited in the sidecar; the elementary path-count transfer is proved above and not attributed to an external source.
