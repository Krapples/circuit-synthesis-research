# Post-Tal formula shrinkage and transfer to DAGs

**Review date:** 2026-12-01. **Question:** What post-Tal (2014) shrinkage advances matter for formula/circuit comparisons, and does any theorem give restriction shrinkage for arbitrary shared fan-in-two DAGs as a function of edge excess (e)?

## Verdict

The strongest directly comparable total-function result remains Tal’s expected (O(p^2L+p\sqrt L)) bound for binary De Morgan formulas under independent (p)-random restrictions, already covered in [the algebraic/restriction topic note](../papers/algebraic-restrictions-and-formula-shrinkage.md#formula-shrinkage-under-random-restrictions). Later work broadens the **restriction distributions** and strengthens **tail probability** or targets other formula-like models. It does not replace the formula-tree model with unrestricted shared binary DAGs.

The closest explicit bounded-fan-out/shared-computation result found is Cavalar–Lu’s shrinkage method for **comparator circuits**. Their objects are ordered sequences of comparator gates acting on persistent wires; their restrictions remove wires, and a separate structural theorem bounds the number of useful gates by a quadratic function of wire count. The model is neither arbitrary Boolean fan-in-two DAGs nor parameterized by (e=B-m+1). It is a useful research analogue, not a transferable theorem.

No reviewed post-2014 primary source proves a general restriction bound for arbitrary (B_2) DAGs in terms of excess (e), maximum fan-out, or shared-gate count. This is a bounded literature result, not a proof that no such paper exists.

## Results after Tal

### Formula-aware high-probability restrictions

Komargodski, Raz, and Tal, “Improved Average-Case Lower Bounds for De Morgan Formula Size: Matching Worst-Case Lower Bound,” ECCC TR13-058 revision 2 (final draft of the 2017 journal article). The published version is *SIAM Journal on Computing* 46(1), 37–57 (2017), DOI [10.1137/15M1048045](https://doi.org/10.1137/15M1048045); preliminary versions appeared at STOC 2013, pp. 171–180 and FOCS 2013, pp. 588–597. The ECCC full text was reviewed, including Definitions 2.1–2.4 and Theorem 4.2.

Their model is a binary De Morgan **formula tree**, with AND/OR internal gates, literals at leaves, and leaf count (L(F)). A (p)-random restriction independently leaves each input alive with probability (p), otherwise fixing it uniformly to 0 or 1. The expected Tal/Håstad theorem is used in the analysis, but the high-probability theorem uses a distribution Τ\(_k\) that depends on the formula structure: it consists of *random-valued* restrictions leaving exactly (k) variables. For any formula of size at most (n^c), for sufficiently large (n) and (c''\log n\le k\le n),

\[
\Pr_{\rho\sim T_k}\!\left[L(F|_\rho)\le \operatorname{polylog}(n)(k/n)^2L(F)\right]\ge 1-2^{-\Omega(k)}.
\]

The polynomial factor is in (n), and the distribution takes the input formula’s structure into account; this is **not** a high-probability claim under the ordinary independent (R_p) distribution. The proof iteratively restricts heavy variables and partitions the tree into almost-independent subformulas, then applies concentration (ECCC §§4, pp. 10–13; Theorem 4.2, p. 10). The use is average-case lower bounds, not a circuit-size theorem.

### Random projections and structured shrinkage

Filmus, Meir, and Tal, “Shrinkage under Random Projections, and Cubic Formula Lower Bounds for \(\mathsf{AC}^0\),” arXiv:2012.02210 (3 Dec 2020; full version), appeared as an extended abstract at ITCS 2021 and as *Theory of Computing* 19(7), 1–51 (2023), DOI [10.4086/toc.2023.v019a007](https://doi.org/10.4086/toc.2023.v019a007). The journal PDF is [here](https://theoryofcomputing.org/articles/v019a007/v019a007.pdf). I reviewed §§3–4 and Theorems 3.6–3.7 and the main application.

Their **De Morgan formulas** remain trees, with binary AND/OR and literals at leaves; size is leaf count. A projection may map each original input to a constant, an output variable, or its negation. For a (q)-fixing projection distribution, conditioning on all other assignments must leave each original variable assigned to a given output literal at probability at most a (q_\sigma) factor times the probability of fixing it to constant σ; write (q=\sqrt{q_0q_1}) (Definition 3.4, ToC pp. 7–8). Theorem 3.6 (p. 9) says for a formula φ of size (s), depth (d),

\[
\mathbb E[L(\phi|_{\boldsymbol\pi})]=O(q^2d^2s+q\sqrt{s}).
\]

The depth-free Corollary 3.7 incurs (s^{1+O(1/\sqrt{\log s})}) and (s^{1/2+O(1/\sqrt{\log s})}) factors after formula balancing. The ordinary (p)-random restriction is a fixing projection with (q_0=q_1=2p/(1-p)), but their theorem has the (d^2) loss and (q\sqrt{s}) term; it does not improve Tal’s sharper bound. Hiding projections further cover structured restriction distributions (e.g. choose which variables survive, then substitute literals) and yield shrinkage through the fixing-projection reduction (§4). They use these restrictions because standard (R_p) can collapse the AC\(^0\) function whose formula lower bound is sought. The output is a cubic De Morgan formula lower bound for an explicit AC\(^0\) function, not a lower bound against arbitrary circuits.

The relevant transfer lesson is methodological: restrictions can preserve a hard function’s structure while formulas shrink, if the distribution has a conditional hiding/fixing property. The proof repeatedly reasons at a tree gate about both child subformulas shrinking to constants. Shared DAG consumers invalidate that tree accounting unless all uses of a node are charged together.

### Decision lists and DNF/CNF

Rossman, “Shrinkage of Decision Lists and DNF Formulas,” ITCS 2021, LIPIcs 185, Article 70, pp. 70:1–70:14, DOI [10.4230/LIPIcs.ITCS.2021.70](https://doi.org/10.4230/LIPIcs.ITCS.2021.70); arXiv:2012.05132 (9 Dec 2020). The full conference paper was reviewed (Theorems 1–3, pp. 2–3).

For a Boolean function (f), let (DL(f)) be its **minimum decision-list length** (a list of conjunctive clauses paired with arbitrary output values, where the clauses cover the Boolean cube). Under the usual independent (p)-random restriction (R_p), Theorem 3 gives

\[
\mathbb E[DL(f|_{R_p})]\le DL(f)^{\gamma(p)},\qquad
\gamma(p)=\log_{2/(1-p)}\!\left(\frac{1+p}{1-p}\right).
\]

For Boolean (f), the same inequality holds for (DNF(f)+1) (and (CNF(f)+1)) on the two sides. The exponent is close to best possible: γ\((p)\) cannot be reduced below \(\log_2(1+p)\) in general; at (p=\sqrt5-2\), the upper bound is a square-root exponent. It is a semantic minimum-size representation result for DNF/decision lists; DNF can be represented as a formula tree, but the theorem does not describe arbitrary formula shrinkage beyond the already known formula theorem, still less DAG gate count.

## The bounded-fan-out analogue: comparator circuits

Cavalar and Lu, “Algorithms and Lower Bounds for Comparator Circuits from Shrinkage,” first ITCS 2022, LIPIcs 215, Article 34, pp. 34:1–34:21, DOI [10.4230/LIPIcs.ITCS.2022.34](https://doi.org/10.4230/LIPIcs.ITCS.2022.34); expanded journal version *Algorithmica* 85, 2131–2155 (2023), DOI [10.1007/s00453-022-01091-y](https://doi.org/10.1007/s00453-022-01091-y), received 1 Aug 2022, accepted 29 Dec 2022, first published 13 Jan 2023, issue July 2023. Both primary full texts were reviewed; theorem statements and definitions below are from the ITCS version, §§1–3 and 5–6.

A comparator circuit is a sequence of gates, each applying \((x,y)\mapsto(x\land y,x\lor y)\) to an ordered pair of persistent wires, with input wires labeled by literals and one designated output wire. Size is the number of comparator gates. It is a restricted bounded-fan-out model (the authors say so explicitly), not a general Boolean circuit with arbitrary two-input gate labels and shared DAG semantics. A restriction fixes input variables; fixing a wire requires gate-removal and re-wiring.

Theorem 1 (ITCS pp. 34:3–4) is an average-case hardness result: for (k\ge c\log n) there is a polynomial-time computable (f_k\) such that every comparator circuit with at most (n^{3/2}/(d k\sqrt{\log n})) gates agrees with (f_k\) on at most (1/2+2^{-\Omega(k)}) of inputs. The #SAT algorithm (Theorem 2) counts satisfying inputs for circuits up to the same gate threshold in (2^{n-k}\operatorname{poly}(n)) time for (k\le n/4). These are not direct shrinkage theorem statements.

Their structural shrinkage is in **wire count**. A comparator circuit with ℓ nontrivial wires and (s) gates satisfies ℓ\le s (definition §2.1). After eliminating useless gates, Lemma 8 shows every comparator circuit on ℓ wires has an equivalent one on those wires with at most \(\ell(\ell-1)/2\) gates (ITCS p. 34:9). A block restriction chooses a set of (k) surviving variables by grouping input positions and fixing the rest; it guarantees a small wire set (not an (R_p) expectation for arbitrary wires), and the wire-to-gate bound supplies a small equivalent restricted comparator circuit. The paper explicitly identifies direct gate shrinkage exponent (>1/2) as an open direction (ITCS p. 34:4). Its wire parameter and topology-specific gate-removal operations do not equal local binary edge excess.

Comparator circuits are the one concrete relevant precedent for analyzing a shared/bounded-fan-out architecture under restrictions. The result suggests a structural recipe: find a restriction-sensitive incidence quantity, then prove a reduced-form theorem bounding gate count from that quantity. It gives no such recipe or theorem for arbitrary (B_2) DAGs.

## Transfer audit against local work

The existing [formula shrinkage section](../papers/algebraic-restrictions-and-formula-shrinkage.md#formula-shrinkage-under-random-restrictions) already records the Håstad–Tal (O(p^2L+p\sqrt L)) formula bound and correctly states the tree/DAG boundary. This review adds (a) formula-aware high-probability restrictions, (b) fixing/hiding random projections, (c) DNF/decision-list shrinkage, and (d) a bounded-fan-out comparator-circuit analogue.

For the local complete-frontier/low-excess circuit work, none of these papers gives an (e)-dependent shrinkage theorem. In a fan-in-two DAG, a single shared child can occur at several parent inputs. Restricting one variable can simplify some paths while leaving other consumers active; counting formula leaves after unrolling can expand exponentially in depth. A maximum fan-out cap alone would allow an (r^d) worst-case unfolding for depth (d), so this is not a useful transfer absent another bound. Small excess may limit repeated edges in a *trimmed reduced circuit* under the local hypotheses, but the literature reviewed here does not combine that fact with random-restriction shrinkage, nor prove that restriction preserves a comparably small excess/reduced representation.

**Actionable opportunity:** formulate a restriction lemma directly for trimmed (B_2) DAGs using an incidence potential that includes input-to-gate uses, repeated-provider ports, and shared descendants. State whether the restricted graph may be re-reduced and whether the measure is gates, edges, ports, or excess. A promising special-case proof target is excess (e=0) (formula/tree), where Tal applies after establishing exact model conversion; then investigate whether each additional repeated port admits only a bounded expected number of surviving copies. Comparator circuits show wire shrinkage plus a quadratic reduced-core gate bound can suffice, but the theorem’s comparator-specific wire reorderings must be replaced by verified (B_2) transformations.

## Coverage and classifications

| Claim | Mathematical correctness | Publication status | Relation to local excess/sharing |
|---|---|---|---|
| Komargodski–Raz–Tal formula-aware high-probability shrinkage | Theorem 4.2 full ECCC text reviewed; restriction distribution depends on formula; no local implementation replay | ECCC 2013 revision 2 final draft; STOC/FOCS 2013 preliminary versions; SIAM J. Comput. 2017 | Formula tree only; no excess/FPT bound |
| Filmus–Meir–Tal fixing-projection formula shrinkage | Theorem 3.6, corollary and definitions reviewed in full journal version | Published Theory of Computing 2023; earlier arXiv 2020/ITCS 2021 abstract | Generalizes distribution, retains formula tree; does not transfer to DAGs |
| Rossman decision-list/DNF shrinkage | Theorem 3 reviewed in full proceedings text | Published ITCS 2021 | Different semantic representation measures; no shared-DAG claim |
| Cavalar–Lu comparator circuit wire shrinkage | Definitions, structural lemma and theorem sections reviewed; no independent reproof | ITCS 2022 and Algorithmica 2023 versions | Bounded-fan-out comparator topology; wire measure and model-specific simplification, not local excess |
| Arbitrary binary DAG shrinkage in (e) | Open in this review; no theorem located in scoped searches | No source identified | No transfer justified; local research opportunity remains open |

**Search scope (not exhaustive):** searched citation/author/title chains and exact phrases for “formula shrinkage,” “random projections,” “random restriction,” “bounded fan-out,” “DAG,” “shared gates,” and “circuit shrinkage” for 2014–2026; checked ECCC, arXiv, ITCS/Dagstuhl, Theory of Computing, SIAM, Springer/Algorithmica, DOI and author-hosted full texts. Post-2023 searches returned no primary theorem matching arbitrary (B_2) DAG shrinkage by excess; 2024–2026 no-match remains a bounded-search observation. No separate billed API used.
