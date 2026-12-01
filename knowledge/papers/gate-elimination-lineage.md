# Gate-elimination lineage: proof techniques and model ceilings

**Reviewed:** 2026-12-01. External statements are source-grounded; this is not an independent proof audit of lengthy case analyses. Local results are compared from repository records, not reproved.

## Model key

- `B₂`: all 16 binary Boolean operations; internal binary gates counted; fan-out/depth unrestricted. Used by Demenkov–Kulikov, Find et al., Li–Yang, Mishra–Santhanam, and some Chen–Kabanets results.
- `U₂ = B₂ \ {XOR, XNOR}`: 14 binary operations. NOT is not a binary gate in this definition. Schnorr’s exact parity result is here; the same `3(n−1)` count is often stated for De Morgan AND/OR with NOT free.
- In `B₂`, parity costs exactly `n−1` gates because XOR is an available operation. Do not transfer the `U₂`/De Morgan `3(n−1)` result to `B₂`.
- Repository models include free-NOT binary AIG count, counted AND/OR/NOT gates, monotone AND/OR gates, and partial-label synthesis. Those costs/promises differ. In particular, free NOT vs counted NOT and complete function vs partial samples must be stated explicitly.

The elimination template has three obligations: (i) allowed restrictions preserve a hard target class; (ii) normalize/transform the circuit soundly; (iii) prove a potential drops or amortizes. A lower bound must account for gates, disappearing inputs, protected coordinates, newly created bottlenecks, and terminal residual cost.

## Lineage

### Schnorr parity

The full-basis baseline is `C_B₂(PARITY_n)=n−1`. In `U₂`, Schnorr’s theorem is `C_U₂(PARITY_n)=3(n−1)`, also the De Morgan binary AND/OR gate count with NOT free. The full-text exposition in the MIT gate-elimination notes, §1, Theorem 1.2, pp. 3–4, normalizes a minimum circuit, fixes a variable of out-degree one, simplifies at least three gates while preserving parity on n−1 inputs, and inducts from n=2. The original Schnorr 1974 primary paper was not obtained; this is a theorem-level review through a later exposition.

Reusable invariant: for a target whose restrictions remain in a class with a known minimum, choose a low-fan-out input and prove a definite simplification loss. The sharp count depends on parity’s symmetry and the XOR-excluding basis. It does not imply 3 gates per input for general B₂ functions or partial promise tables.

### Stockmeyer and multi-variable restrictions

Larry J. Stockmeyer, “On the Combinational Complexity of Certain Symmetric Boolean Functions,” *Mathematical Systems Theory* 10 (1977), 323–336, DOI 10.1007/BF01683282. The primary abstract/metadata and the theorem statement in Jukna’s later textbook §5.4 were reviewed; full original proof text was unavailable. It gives bounds roughly `2n` to `2.5n−O(1)` for selected symmetric functions over arbitrary binary operations; for fixed m≥3, `MOD_m` requires `2.5n−O(1)`. Its value-vector criterion illustrates how multi-variable substitutions (including fixing XOR relations) can outperform a one-variable induction.

Wolfgang Paul, “A 2.5n-Lower Bound on the Combinational Complexity of Boolean Functions,” *SIAM J. Comput.* 6(3), 427–443 (1977), DOI 10.1137/0206030, proves `2.5n` for a special storage-access function sequence over the full binary basis and derives a circuit/formula tradeoff. This is not a generic symmetric-function theorem. The broader lesson is that any claimed elimination ceiling must state the number of substitutions per induction step and whether the argument is function-specific or uniform over a class.

### Chen–Kabanets: parity correlation and #SAT

Ruiwen Chen and Valentine Kabanets, “Correlation Bounds and #SAT Algorithms for Small Linear-Size Circuits,” ECCC TR14-184 (2014), COCOON 2015, LNCS 9198, pp. 211–222, DOI 10.1007/978-3-319-21398-9_17. Full conference PDF §§1–3 and theorem statements reviewed. They analyze unrestricted-fan-out `U₂` and `B₂` circuits with different restriction rules/thresholds.

For `U₂`, Theorem 2 (conference PDF p. 8) bounds parity correlation by `2^{-Ω((3n−s)^2/n)}` for size s<3n. Corollary 1 gives deterministic #SAT time `2^{n−Ω((3n−s)^2/n)}`. The proof uses concentrated shrinkage of a circuit potential under random restrictions, then a decision-tree size and parity-correlation bound. Their B₂ results are near the 2.5n threshold, not a general explicit worst-case lower bound above 3n. These are algorithmic/average-case consequences, not a worst-case theorem for encoded SAT functions.

Reusable invariant: prove concentration of remaining potential over a restriction process, not merely existence of one good fixing. A PEqualNP transfer would first need restrictions preserving the encoded language and a potential controlling the local gate model; a finite synthesis exclusion alone gives no #SAT speedup.

### Demenkov–Kulikov: affine dispersers and `gates + inputs`

Evgeny Demenkov and Alexander S. Kulikov, “An Elementary Proof of a 3n−o(n) Lower Bound on the Circuit Complexity of Affine Dispersers,” MFCS 2011, LIPIcs 11, pp. 256–265, DOI 10.1007/978-3-642-22993-0_25; full ECCC TR11-026 text reviewed, especially §§1–4 and proof/corollary (PDF pp. 1–8). A dimension-d affine disperser f:F₂ⁿ→F₂ is nonconstant on every affine subspace of dimension at least d. For d=o(n), the paper proves B₂ size at least `3n−o(n)`.

Its invariant is `μ(C)=gates(C)+inputs(C)`, not gate count alone. Affine substitutions `x_i←⊕_{j∈J}x_j⊕c` restrict f to affine subspaces; disperser nonconstancy permits n−o(n) substitutions before trivialization. Each step decreases μ by at least four or makes the output constant, giving gates ≥3n−o(n) after subtracting the initial n inputs. This relies on XOR-linear structure and a selected first nonlinear gate; it is not ordinary constant fixing.

### Find–Golovnev–Hirsch–Kulikov: troubled gates

Magnus Gausdal Find, Alexander Golovnev, Edward A. Hirsch, Alexander S. Kulikov, “Improving 3n Circuit Complexity Lower Bounds,” ECCC TR15-166 Rev. 2 (dated 2022; initial 2015), with FOCS 2016 predecessor. Full Rev. 2 §§1–7 reviewed. It states the model as binary Boolean DAGs with unrestricted depth/fan-out and internal binary gates counted (PDF pp. 1–2). For affine dispersers it proves `(3+1/86)n−o(n)` in B₂ (abstract/Theorem 1.1). Rev. 2 should be cited because it corrects an earlier case-analysis issue.

The proof uses fair semi-circuits with cyclic XOR portions so affine restrictions can be realized. Its potential tracks gates/inputs and troubled bottleneck configurations. An elimination either removes more than three gates while introducing bounded trouble, or removes three gates and destroys existing trouble; amortization improves on the `gates+inputs` baseline. This potential and case analysis are tied to B₂ affine dispersers, not arbitrary local SAT functions.

### Li–Yang: reduce troubled structures

Jiatu Li and Tianqi Yang, “3.1n−o(n) Circuit Lower Bounds for Explicit Functions,” STOC 2022, pp. 1180–1193, DOI 10.1145/3519935.3519976; ECCC TR21-023 (2021). Full ECCC theorem and proof overview reviewed. Theorem 1.1 gives `3.1n−o(n)` B₂ gates for affine dispersers of sublinear dimension, improving `(3+1/86)n−o(n)`. Their finer case analysis exploits adjacent trouble, connected gate groups eliminated together, and local structure in hard cases to avoid creating so many troubled configurations.

This strictly improves the coefficient for the same B₂ affine-disperser class. It is not merely a stronger generic `gates+inputs` estimate; it refines the trouble amortization. Mishra–Santhanam Rev. 1 later improves the explicit B₂ coefficient using a different invariant.

### Mishra–Santhanam Rev. 1: independent parameters and a refuter

Om Swostik Mishra and Rahul Santhanam, “An Explicit 4n−O(log n) Size Lower Bound against General Boolean Circuits,” ECCC TR26-260 Rev. 1 (report dated 2026-10-19, revision posted 2026-11-03). Full primary report reviewed, §§1–4 and Theorem 4.1 proof (PDF pp. 1–21). Theorem 4.1: for a polynomial-time computable dimension-d affine disperser f:F₂ⁿ→F₂, any B₂ circuit of size below `4n−10d` can be refuted by a deterministic polynomial-time algorithm producing an input x with C(x)≠f(x). Hence a correct circuit needs at least `4n−10d` gates. An explicit d=O(log n) disperser yields an explicit P function with `4n−O(log n)` gates. Rev. 1 improves the authors’ prior-version `3.5n−O(log n)` theorem; no peer-reviewed venue was verified.

The central invariant tracks independent parameters specifying input values, rather than repeatedly substituting only original input variables. Affine and quadratic reparameterizations preserve parameter count while changing restrictions; a weighted potential tracks the fair semi-circuit. This handles bottlenecks without explicitly enumerating troubled gates as in FGHK/Li–Yang. The result is stronger in leading coefficient for the same broad B₂ affine-disperser setting, but not a lower bound for the repository’s SAT-string target without a length- and cost-controlled embedding.

## Ceiling claims and limits

### Constructive refuters are a separate output of elimination proofs

Carmosino–Dang–Jackman, “Constructive Separations from Gate Elimination,” arXiv:2604.23958v1 (2026-04-27; no peer-reviewed venue verified), full text reviewed. In the De Morgan model with binary gates charged and NOT free, Theorems 3/13 give a polynomial-in-(N) refuter for MUX(_n) below (2N+\log N-2), (N=2^n). For B₂ circuits with (mu(C)=\sigma(C)+\eta(C)), where (eta) counts input variables read, Theorem 5 / Lemma 15 algorithmically finds a dimension-(d) affine subspace on which any circuit satisfying (mu(C)<4(n-d)) is constant. Together with an explicit affine disperser, Corollary 6 yields a (P^{NP})-constructive separation at (3n-o(n)); the refuter itself returns a constant subspace, while the NP oracle finds a target value differing there.

Theorems 7/18 provide polynomial-time counterexamples for suboptimal De Morgan parity circuits. Theorem 17 extends to an incorrectly claimed optimal circuit of exactly (3(n-1)) gates by recognizing the rigid characterization of optimum parity circuits in Appendix A. This exact-size extension depends on parity's optimum-circuit structure and is not a general property of gate-elimination lower bounds. The February 2026 Carmosino–Dang–Jackman convergent-rewriting paper remains a distinct source, despite overlapping authors and parity constructivity.

These algorithms construct witnesses for selected total-function bounds; they do not increase the underlying size lower bounds. The affine result's model and complexity class do not automatically transfer to the repository's free-NOT AIG, partial labels, or SAT-string target. Local finite UNSAT proofs and runtime are not refuters without a target-evaluation and restriction-preservation argument. See the [full second-pass review](../reviews/constructive-gate-elimination-second-pass.md).

Golovnev, Hirsch, Knop and Kulikov, “On the Limits of Gate Elimination,” MFCS 2016, LIPIcs 58, Article 46, pp. 46:1–46:13, DOI 10.4230/LIPIcs.MFCS.2016.46. Full primary article §2 and theorem/table summary reviewed. It bounds a specified generic induction framework: for fixed number of substitutions per step, its attainable linear coefficient has a ceiling depending on that batch size. It does **not** establish a universal ceiling for all circuit lower-bound methods or all potentials. Multi-substitution, input-weighted measures, function-specific analysis, troubled-gate amortization, and parameter-space reparameterization change the framework ingredients; the paper’s own comparison discusses these distinctions.

Golovnev, Kulikov, Smal and Tamaki, “Gate Elimination: Circuit Size Lower Bounds and #SAT Upper Bounds,” *Theoretical Computer Science* 719 (2018), 46–63, DOI 10.1016/j.tcs.2017.11.008. Full author version, Theorem 3.1 and applications, reviewed in the repository’s `foundations.md`. This framework maps a circuit class, substitutions and a complexity measure to a splitting profile, yielding disperser-based circuit lower bounds and #SAT algorithms. Examples include average-case 3.24n U₂ and 2.59n B₂ bounds with corresponding #SAT cutoffs. These are not explicit worst-case B₂ lower bounds above the affine-disperser record.

## Local recursive elimination and PEqualNP

Repository records describe distinct mechanisms:

1. `sat-search/NOTES_SAT_ENCODING_BOUNDS.md`: complete total SAT-string target and encoding-specific restrictions, including repeated gate elimination for a repeated-XNOR core. The accounting distinguishes free-NOT binary gate count from counted-NOT circuit size. Every restriction must preserve an exact nonconstant cofactor.
2. `sat-search/NOTES_SYNTHESIS_FOLLOWUP.md`: partial-label synthesis branches on earliest gates/readers, using monotone label preservation and positive/negative sample-pair collisions to exclude finite gate budgets. This is not a total-function explicit lower bound.
3. `sat-search/NOTES_COMPLETE_FRONTIER.md`: complete-function frontier algorithm tracks provider patterns and exact residual cofactors; collisions with unequal cofactors reject, equal ones merge, exhausted providers are forgotten. This is exact synthesis, not a lower-bound potential by itself.
4. `sat-search/NOTES_PORT_CERTIFICATES.md`: complete monotone certificate/port ranks and DAG-excess accounting; a structural method separate from gate elimination.

Actionable transfers:

- Track exact residual target plus an accounting identity; consider `gates + λ·unprocessed inputs + structural debt` only with a proof that each term changes correctly under the selected restriction.
- Count future debt explicitly: FGHK/Li–Yang show that removing gates can create troublesome sharing configurations. Local provider-pattern and port states offer a natural bookkeeping substrate, but the potential needs a local proof.
- Reparameterization helps only if SAT-description restrictions preserve a hard promise. Arbitrary affine maps on bits may violate delimiters, literal IDs, or satisfiability semantics. First prove a language-preserving restriction/reduction.
- A Chen–Kabanets-style average-case/#SAT direction would require a restriction distribution preserving the count of satisfying strings and concentrated shrinkage in the exact local cost model.
- State any “elimination ceiling” with its basis, substitution batch, normalized circuit class, potential, and terminal cost. The ceiling paper limits its framework, not all conceivable elimination arguments.

## Model-matched summary

| Result | Model and target | Claim | Comparison |
|---|---|---|---|
| Schnorr | U₂/De Morgan parity | Exact 3(n−1) | B₂ parity is n−1; special target only |
| Stockmeyer | B₂ selected symmetric functions | Up to 2.5n−O(1) | Historical function-specific bound |
| Chen–Kabanets | U₂/B₂ small circuits | Correlation and #SAT | Algorithmic consequence, not general worst-case lower bound |
| Demenkov–Kulikov | B₂ affine disperser | 3n−o(n), μ=gates+inputs | Improved by subsequent disperser methods |
| Find et al. Rev.2 | B₂ affine disperser | (3+1/86)n−o(n), trouble potential | Improved by Li–Yang/M–S |
| Li–Yang | B₂ affine disperser | 3.1n−o(n) | Improved in leading coefficient by M–S Rev.1 |
| Mishra–Santhanam Rev.1 | B₂ affine disperser dimension d | 4n−10d; explicit 4n−O(log n) | Strongest reviewed explicit result in this lineage; target transfer open |
| Local partial-label synthesis | Partial labels, monotone/specific local basis | Finite computational gate exclusions | Not comparable to total B₂ disperser bounds |
| Local SAT-string theorem | Complete encoded function; NOT accounting varies | Encoding-specific restrictions | No preserving reduction to disperser result established |

## Review limits

Schnorr’s primary 1974 text and Stockmeyer’s full original proof were not retrieved; theorem statements were checked in later exposition/textbook plus primary metadata. FGHK Rev. 2 (2022) is used instead of its initial 2015 proof text. No external Lean builds/reproofs were conducted. ECCC Rev. 1 for Mishra–Santhanam is a technical report, not labeled peer reviewed. The `4n−O(log n)` theorem and the Yianni–Allahyar `(17/7)n−o(n)` theorem concern different total functions; coefficient comparison alone does not transfer either result to `PEqualNP.Search.SAT`.
