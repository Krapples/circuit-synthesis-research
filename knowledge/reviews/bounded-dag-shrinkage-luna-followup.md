# Random restriction shrinkage for shared DAGs: Luna follow-up

**Reviewer:** Luna
**Date:** 2026-12-01
**Scope:** Bounded literature pass on whether formula shrinkage or bounded-fan-out results yield a native random-restriction bound for shared binary Boolean DAGs parameterized by local excess/cycle rank. Existing repository work includes a derived (2^e) cycle-space unfolding bound. No shared index, bibliography, queue, or topic document was changed.

## Conclusion

The reviewed primary literature gives strong shrinkage for De Morgan formula *leaf size* and a separate wire-shrinkage method for comparator circuits. I found no reviewed theorem for arbitrary shared AND/OR/NOT DAGs whose restricted minimum gate count is bounded directly in terms of the repository's excess (e), maximum fan-out, or a sharing parameter. This is a bounded-search result, not evidence that no such theorem exists.

The local (2^e)-unfolding transfer remains the only directly applicable quantitative relation found: for a fixed, connected, trimmed single-output binary DAG with edge-occurrence multigraph cycle rank (e), unfolding paths yields a formula of size (S=O((m+B)2^e)). Tal's formula theorem then gives

\[
\mathbb E_{\rho\sim R_p} D_{\min}(f|_\rho)
\le O\!\left(p^2(m+B)2^e+p\sqrt{(m+B)2^e}\right),
\]

up to the fixed binary formula size convention. This is a derived combination of a local graph argument and a formula theorem. It is not native DAG shrinkage: the bound pays for all unfolded sharing, and it may be far above the original gate count when (e) grows.

## Source-grounded findings

### Tal: expected shrinkage for a minimum formula

Avishay Tal, “Shrinkage of de Morgan Formulae from Quantum Query Complexity,” ECCC TR14-048 (2014), Revision 1 (2016); published as “Shrinkage of de Morgan Formulae by Spectral Techniques,” FOCS 2014, pp. 551–560, DOI [10.1109/FOCS.2014.65](https://doi.org/10.1109/FOCS.2014.65). Full ECCC Revision 1 text was read, including pp. 1–2 (formula and restriction definitions; Theorems 1.1–1.2), pp. 3–4 (proof outline), and the theorem proof sections. ECCC paper: <https://eccc.weizmann.ac.il/report/2014/048/>.

**Theorem 1.2.** For every Boolean (f) and (p>0), under (R_p), which independently leaves each variable unset with probability (p) and otherwise fixes it to a uniformly random bit,

\[
\mathbb E_{\rho\sim R_p}[L(f|_\rho)] = O\!\left(p^2L(f)+p\sqrt{L(f)}\right),
\]

where (L) is minimum De Morgan formula leaf size. Both terms are necessary up to constants for parity. The formula is a binary AND/OR tree with literals at leaves. The proof route uses the formula-to-quantum-query upper bound (Q_2(f)=O(\sqrt{L(f)})), approximate degree/Fourier tail control, and a decomposition into small formulas for the general-(p) case. This statement does not count DAG gates.

Tal improves Håstad's 1998 formula theorem by removing logarithmic factors. Håstad's own theorem concerns the same formula model and includes logarithmic losses; neither theorem provides a shared-circuit guarantee. The exact source theorem and the model boundary are preserved here instead of transferring the result to the DAG gate count.

### Cavalar–Lu: comparator wire shrinkage, not arbitrary DAG shrinkage

Bruno P. Cavalar and Zhenjian Lu, “Algorithms and Lower Bounds for Comparator Circuits from Shrinkage,” ITCS 2022, LIPIcs 215, Article 34, pp. 34:1–34:21, DOI [10.4230/LIPIcs.ITCS.2022.34](https://doi.org/10.4230/LIPIcs.ITCS.2022.34); expanded journal version, *Algorithmica* 85, 2131–2155 (2023), DOI [10.1007/s00453-022-01091-y](https://doi.org/10.1007/s00453-022-01091-y), arXiv:2111.14974. The full journal text was read, including its comparator definition and structural Lemma 8, restriction Lemma 15/Appendix B, Theorems 1–3, and the authors' stated open problems. Full text: <https://arxiv.org/abs/2111.14974>.

Comparator circuits are ordered AND/OR comparator gates acting on persistent wires, with one output wire. Their bounded-fan-out/wire model is distinct from a general Boolean DAG. The key structural fact (Lemma 8, citing Gál–Robere) is that any comparator function with ℓ wires has an equivalent comparator circuit with at most ℓ(ℓ−1)/2 gates. Lemma 15 gives a pseudorandom restriction for a comparator function with ℓ=n^{\Omega(1)} wires, using (p=\ell^{-2/3}), under which surviving wire complexity is at most (2^{O(\sqrt{\log \ell})}p\ell), except with probability at most (2\ell^{-c}), for any fixed constant (c). The proof is in Appendix B. Wire shrinkage plus the wire-to-gate structural lemma supports their average-case lower bounds and PRG results (Theorems 1 and 3; journal text pp. 3–5 and 14–16).

The technique is instructive because the authors explicitly explain why direct gate-count shrinkage is hard: fixing a nontrivial wire may only delete its incident gate. They instead shrink wires and invoke a comparator-specific quadratic gate bound. Nothing in Lemma 8 or Lemma 15 applies to arbitrary AND/OR/NOT DAGs, and the parameter is wire count, not local (e=B-m+1). The analogy is a proof-design hint only; a transfer requires a representation and reduction theorem preserving the relevant circuit function and restriction semantics.

## Comparison with the repository result

The local graph convention has (m+B) vertices and (2B) edge-labelled operand occurrences, with one output vertex and a connected trimmed output cone. Thus (e=2B-(m+B)+1=B-m+1) is the underlying undirected multigraph cycle rank. For each fixed vertex, the incidence vectors of directed paths from it to the output lie in an affine translate of the cycle space; the difference of two paths is an even subgraph. There are therefore at most (2^e) such paths. Copying each gate once per output path yields the existing (O((m+B)2^e)) formula-size upper bound. Parallel/repeated operand occurrences must remain separate edges for this argument.

Combining this with Tal is sound as a *function-complexity* bound because minimum DAG gate count is at most the size of any formula for the restricted function. It does not show that a restriction preserves the original circuit's excess, nor that the simplified restricted DAG has excess at most (e). It also does not prove the complete-table distinction-deficit FPT algorithm, an arbitrary shared-DAG lower bound, or an (e)-dependent shrinkage exponent on original DAG size.

The comparator result is the closest reviewed native bounded-fan-out precedent, but the local identity “maximum fan-out ≤ e+1” does not make a Boolean DAG into a comparator circuit. Fan-out bounds, wire counts, comparator gate sequences, and cycle rank are different structural parameters. The local model allows arbitrary reconvergence and shared descendants subject to the global excess accounting.

## Actionable research directions

1. Keep the Tal-plus-unfolding consequence as an explicit (2^e)-cost corollary; do not relabel it DAG shrinkage.
2. For (e=0), verify the local trimming/model conversion to a De Morgan formula and use Tal directly. Treat constants, repeated inputs, output conventions, and NOT phases explicitly.
3. For (e=1), analyze a single chord / one unit of fan-out surplus. Test whether a bounded interface decomposition permits applying formula shrinkage to pieces with an additive reconstruction cost, instead of duplicating every path globally.
4. Search for a native lemma on expected gate deletion under restrictions that uses incidence or fan-out surplus, not just maximum fan-out. Any candidate must count all surviving consumers of shared nodes.
5. Do not claim a sharper (p^{\gamma(e)}B) term or preservation of excess without a separate proof. A finite counterexample search could first compare one-chord circuits against restrictions, but cannot establish the general theorem.

## Classifications and review limits

| Claim | Mathematical correctness | Publication status | Relation to local research |
|---|---|---|---|
| Tal Theorem 1.2 | Full theorem and proof sections source-reviewed; no independent reconstruction | Peer-reviewed FOCS 2014; ECCC full revision 2016 | Established formula leaf-size result; no DAG gate-count conclusion |
| Cavalar–Lu comparator shrinkage | Full model, theorem, and proof appendix source-reviewed; no independent replay | Peer-reviewed ITCS 2022 and *Algorithmica* 2023 | Native to comparator wire model; analogous method only |
| (2^e) unfolding plus Tal corollary | Local graph derivation plus source theorem; not machine-checked in this pass | Derived local result, not separately published here | Useful quantitative transfer, still exponential in (e) and charged to formula expansion |
| Direct excess-parameterized DAG shrinkage | No matching source identified in this bounded pass | Unresolved | Potential research opportunity only; no originality claim |

**Search scope:** queries included “Boolean circuits random restrictions shared circuits shrinkage DAG few reconvergences fan-out excess,” “random restriction Boolean circuits fan-out shrinkage,” “circuit excess formula size,” “number of paths circuit formula size,” and citation searches through Tal and Cavalar–Lu. Sources checked included ECCC, the ITCS/Dagstuhl proceedings record, arXiv, Springer/Algorithmica, and primary source PDFs. This pass did not perform a systematic dissertation/textbook sweep or a completeness search of all circuit classes.
