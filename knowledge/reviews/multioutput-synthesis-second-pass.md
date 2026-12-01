# Shared multi-output synthesis: second-pass prior-art review

**Scope.** This pass follows the shared-decomposition, common-subexpression and exact-synthesis trails beyond the repository's existing Curtis/Ashenhurst, Scholl–Molitor, Wurth et al., BDD-cut and fanout-free coverage. It adds direct exact shared-gate-count work for a restricted function class and a published QBF exact-synthesis encoding for general multi-output Boolean chains. The findings are not interchangeable: interface width, formula size, mapped area and distinct shared-DAG gate count are different objectives.

## Main findings

1. **A direct shared-DAG gate-count optimization problem is already studied for symmetric subset functions.** Armbruster's BSTSO formulation asks for one common circuit computing a family of AND (or OR/XOR) subset-products, minimizing the number of distinct gates. It proves NP-hardness and approximation results, including APX-hardness for target sets of size three. This is close in objective to shared multi-output synthesis, but the theorem is restricted to one associative symmetric operator and an undirected-forest circuit whose per-target computation is a tree. It does not settle unrestricted Boolean DAG minimization.
2. **Exact QBF synthesis already handles multiple outputs sharing one Boolean chain.** Reichl, Slivovsky and Szeider encode a bounded-length Boolean chain as a QBF, with topology/operator selection existentially quantified and all input assignments universally checked. Incrementing the chain bound determines the optimum in that encoding/model. They also use a QBF resynthesis encoding for multi-output local replacements under implicit don't-cares. These are exact bounded-model formulations, not FPT algorithms or lower bounds.
3. **Grid-based nonlinear programming is another exact optimization route with a fixed-architecture caveat.** Dimopoulos et al. model multiple outputs and a configurable number of levels/gates using mixed-integer nonlinear constraints. “Global optimum” is conditional on solving the selected architecture's optimization problem to completion; it should not be read as unrestricted circuit optimality when the grid cannot represent every DAG in scope or the solver times out.

## Direct prior art: shared symmetric subset circuits

Susanne Armbruster, “Size Minimization For Multi-Output AND-Functions,” arXiv:2401.03263v1 (submitted 2024-01-06), DOI [10.48550/arXiv.2401.03263](https://doi.org/10.48550/arXiv.2401.03263). The reviewed version is v1, a CoRR/arXiv preprint. This pass did not verify a later journal or proceedings publication.

### Model and results

Definition 1 (arXiv HTML, §2, lines 12–39) defines Binary Symmetric Tree Size Optimization (BSTSO). An instance has a variable set and target subsets `T`; for each target it requires the symmetric associative product `∘_{i∈T} x_i`, with examples AND, OR and XOR. A circuit is a DAG of binary `∘` gates, and its underlying undirected graph is a forest. Each target's computing subgraph is a tree; gates can be reused across targets. The objective is the number of gates used in the shared forest. The underlying forest may have several components because different outputs need not share logic. Gate count, rather than depth, literal count or technology area, is the objective.

- **Theorem 2 (lines 52–55):** BSTSO is APX-hard: for some constant `α>1`, no `α`-approximation exists unless P=NP. This remains true when every target has exactly three variables (`k=3`).
- **Theorem 3 (lines 56–70):** the paper gives a `4/3` approximation for `k=3`, a `1.9` approximation for `k=4`, and a `(2/3)k` approximation in general.
- **Theorem 4 and proof (lines 87–100):** NP-hardness is reduced from Vertex Cover. For each graph edge `{i,j}`, the construction includes target `{0,i,j}`; choosing common pair gates corresponds to choosing graph vertices, and the optimum differs from the minimum vertex-cover size by `|E|`.

The proof idea makes sharing explicit: common pairwise products can be selected once and fed into multiple output products, so their cost is paid once. In the reduction, a shared pair gate records a chosen vertex; the accounting maps a common subcircuit back to a cover. This is genuine shared gate-DAG cost, rather than an interface-size proxy.

### Limits and transfer

This problem's outputs are all products over subsets under the same operator. It has no arbitrary gate basis, NOT gates, output-polarity or output-constant choices, or general Boolean decoding. Its “tree size” restriction means each target's cone is tree-shaped, while a gate can be shared across target trees. Thus it is not the unrestricted shared AIG/AND-inverter DAG problem, and the approximation factors do not transfer to other bases or to general Boolean functions. It establishes that even a highly structured family can have hard global sharing decisions; it does not imply hardness at a particular local excess parameter.

**Repository comparison.** Existing multi-output notes treat decomposition-function count and FPGA/LUT mapping; this source supplies a distinct objective and model: minimum distinct binary gates for multiple outputs. It complements the local low-excess and signed-module work but neither subsumes nor contradicts its exact transformations. Any claimed reduction from local modules to BSTSO needs an explicit encoding of the module functions and a proof that all optimal circuits can be normalized to the symmetric-subset form.

## Exact shared-output Boolean-chain synthesis

Franz-Xaver Reichl, Friedrich Slivovsky and Stefan Szeider, “Circuit Minimization with QBF-Based Exact Synthesis,” *Proceedings of the AAAI Conference on Artificial Intelligence* 37(4) (2023), 4087–4094, published 2023-06-26, DOI [10.1609/aaai.v37i4.25524](https://doi.org/10.1609/aaai.v37i4.25524). The primary conference paper is available [from AAAI](https://ojs.aaai.org/index.php/AAAI/article/download/25524/25296). The full published paper was reviewed; see its §§ “Boolean Chains,” “QBF-Based Exact Synthesis,” “Encoding,” “Symmetry Breaking,” and “Circuit Optimization with Resynthesis.”

### Model and encoding

The paper defines a Boolean chain as a topologically ordered sequence of Boolean gates in which earlier gate values can feed later gates and multiple outputs can select from the same chain. For `n` inputs, `m` outputs and chain bound `ℓ`, the QBF encoding uses a quantifier prefix of the form `∃S,F,O ∀I ∃G` (paper's encoding section, approximately pp. 4089–4091): existential selectors encode gate functions/inputs and output choices; universal `I` ranges over every primary-input assignment; existential gate-value variables `G` witness the selected chain's evaluation. Output selectors permit the specified output to be false, an input, or a chain step. The constraints impose equivalence on all input assignments. By increasing `ℓ`, the first satisfiable bound gives the minimum chain length represented by the encoding.

For two-input gates the general construction is presented with a gate-function selector; the paper discusses generalization to larger fan-in. Its Boolean-chain cost counts chain steps/gates. The multi-output chain shares any selected intermediate step across outputs. A user comparing this with AIG size must align the allowed gate functions and inverter treatment; the chain's arbitrary Boolean-gate model is not an AND-only or AND-inverter-only model by default.

A second application performs local circuit resynthesis: the QBF searches for a replacement subcircuit with fewer gates while preserving the enclosing circuit's outputs. The surrounding context induces implicit don't-care input assignments for the replacement. Equivalence is required on care assignments so that the complete circuit's externally visible function remains unchanged. The paper explicitly adds acyclicity constraints where a replacement can feed an input to the replaced region (resynthesis section, around pp. 4091–4092). This guards against a replacement that would create a combinational cycle.

### What is and is not established

The encoding is a finite exact decision procedure for the chosen length and gate model, and iterative bound search yields exact minimum within that model if the QBF calls are decided. It does not prove that the authors' practical resynthesis heuristic finds a globally smallest implementation of the entire starting circuit: the implementation selects local windows and uses bounded/time-limited QBF calls. Their experiments report strong AIG results, including smallest AIGs on more IWLS contest functions than compared tools, but these are empirical results, not universal optimality theorems.

**Repository comparison.** This is direct prior art for a shared multi-output exact-synthesis encoding, and relevant to SynSat's encoding and symmetry questions. It does not by itself provide a structural lower bound, parameterized runtime in gate excess, or sound pruning rules that reduce the search. A comparison with local SAT encodings should pin: allowed gate truth tables/basis; whether NOT is free or charged; output inversion and constants; fan-in and fan-out; whether outputs may select primary inputs directly; exact gate-count convention; and complete versus care-set equivalence. The quantified universal input block checks complete-function equivalence in the global encoding, while local resynthesis uses context-induced don't-cares with external equivalence preserved.

## Fixed-grid nonlinear optimization for multiple outputs

Alexandros C. Dimopoulos, Christos Pavlatos and George K. Papakonstantinou, “Multi-output, multi-level, multi-gate design using non-linear programming,” *International Journal of Circuit Theory and Applications* 50(8) (2022), 2960–2968, DOI [10.1002/cta.3300](https://doi.org/10.1002/cta.3300); preprint [arXiv:2105.07784](https://arxiv.org/abs/2105.07784), submitted 2021-05-17. Full arXiv HTML, §§2–6, was reviewed; the journal publication metadata was checked separately.

The formulation selects a grid with `q` outputs and `p` levels/available gate positions, with a menu including AND, OR, NOT, XOR, NAND, NOR and connection gates. Integer variables choose gate types and sources from prior levels, primary inputs or constants; the objective minimizes active gates. The authors use a global nonlinear optimizer (BARON) and report the global optimum when the selected optimization instance terminates. Some benchmark runs hit an eight-hour limit, in which case only the best solution found is reported (preprint abstract and experimental discussion, §§5–6).

This is a useful exact-optimization formulation and a source of modeling ideas for shared multi-output topologies. Its certificate is only as complete as the selected grid and variable constraints: no unrestricted-DAG completeness theorem was identified in the reviewed sections. A timeout supplies an upper bound/witness at best, not a minimum. Gate menu, constants, output representation and active-gate accounting must be matched before comparing counts with SynSat or PEqualNP.

## Cross-source comparison with decomposition and formula literature

The repository's existing papers remain the authoritative summaries for classical functional decomposition:

- Ashenhurst/Curtis characterize the minimum number of helper bits for a *fixed variable partition* by the number of distinct cofactors on the encoded side (`ceil(log₂ r)`). This minimizes interface width, not the gates needed for helper and decoder functions.
- Scholl–Molitor and Wurth et al. optimize common decomposition functions/subfunction sets for multi-output decomposition, often with ROBDD-based algorithms and FPGA LUT/area objectives. Their “optimal” interface/subfunction claims are not a global minimum in arbitrary shared binary-gate count.
- BDD cuts similarly expose cofactor interfaces/candidate LUT decompositions; cut width, LUT count, mapped area and shared gate count are distinct metrics.
- Fanout-free circuit enumeration concerns formula/tree size or finite-arity structural classes. A formula duplicates repeated computations; a shared DAG counts a common gate once. Formula minima can be upper bounds for DAG minima, not equality in general.

Together, this literature supports using cofactor classes to generate compact interfaces and using joint encodings or common-subexpression choices to price sharing. It does **not** license replacing a total shared-DAG cost by `ceil(log₂ r)`, a number of decomposition functions, a cut size, or a fanout-free formula count without a construction and accounting argument.

## Novelty and correctness classifications

| Claim/result | Mathematical correctness | Publication status | Novelty relative to repository |
|---|---|---|---|
| BSTSO hardness and approximations | Theorems and reduction reviewed in full preprint text; no independent proof replay | arXiv v1 preprint; later venue not verified | Established restricted shared-gate-count prior art; adjacent, not a general synthesis theorem |
| QBF Boolean-chain encoding and local QBF resynthesis | Published encoding sections reviewed; no independent encoding proof or solver replay | AAAI 2023 proceedings | Established exact bounded-model synthesis method; local encoding novelty must be compared structurally |
| Grid MINLP for multi-output circuits | Full preprint formulation/experiments reviewed; solver claims conditional on optimizer and chosen grid | Peer-reviewed journal 2022; arXiv preprint also available | Established optimization formulation; not unrestricted-DAG completeness or a new local structural theorem |
| General arbitrary multi-output minimum shared-DAG theorem parameterized by excess | No such theorem established in this review | Not applicable | Open/unresolved literature question; unsuccessful search is not evidence of originality |

## Actionable implications

1. Keep a **joint multi-output gate-count baseline** separate from decomposition-interface heuristics. For small instances, encode all outputs against a single shared gate pool, and compare it to independent synthesis plus common-subexpression extraction.
2. Reuse the QBF encoding pattern as a reference for the *semantics* of exact shared synthesis: topology/function selectors, universally quantified inputs, explicit output selectors, and acyclicity in local rewrites. Adapt it only after fixing local basis, NOT cost, fanout and output conventions.
3. Explore common-subexpression pruning with a precise cost invariant. BSTSO's reduction shows why choosing a shared pair can be globally coupled across outputs; greedily choosing the most common term needs a proved approximation or lower-bound argument before being used as sound pruning.
4. Turn decomposition results into gate bounds only by charging implementation of both sides: helper subfunctions, decoders, reconvergent sharing, output polarity and fanout. The cofactor count is an interface lower/upper characterization, not a total-cost formula.
5. For low-excess research, ask whether a candidate *shared* DAG's incidence/topology structure admits a DP whose state includes output obligations and cofactor classes. None of these reviewed sources establishes such a parameterized algorithm; this is a concrete open transfer question rather than a novelty claim.

## Search and review record

Search directions covered “multi-output circuit size minimization,” common subexpressions, common subfunctions, functional multiple-output decomposition, exact Boolean-chain synthesis, QBF-based circuit minimization, grid/nonlinear multi-output design, fanout-free enumeration, BDD cuts, and citations forward/backward from Curtis/Ashenhurst, Scholl–Molitor and Wurth et al. Primary sources reviewed in full for this pass: Armbruster arXiv HTML; Reichl–Slivovsky–Szeider AAAI paper; Dimopoulos–Pavlatos–Papakonstantinou arXiv HTML. Existing repository review is relied on for the classical decomposition and formula/BDD source details, not re-reviewed here. Publication status beyond the identified sources remains open where stated.
