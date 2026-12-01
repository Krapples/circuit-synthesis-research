# Functional decomposition, multi-output sharing, and circuit DAG structure

*Research review: 2026-12-01. Full texts reviewed unless labeled otherwise. Scope: classical cofactor decomposition, common sublogic in multi-output functions, DAG cut decomposition, and bounded-fanout enumeration.*

## Local models and the question

The repository's [signed module note](../../sat-search/NOTES_SIGNED_MODULES.md) proves exact one-input/one-binary-gate reductions for specified AND/OR pair modules and canalizing-input peelings, then uses them as preprocessing for complete-function minimization. Its [complete-frontier note](../../sat-search/NOTES_COMPLETE_FRONTIER.md) cuts a *single-output*, connected, fan-in-two circuit at repeated wires; excess above the read-once floor bounds repeated-provider ports, and complete truth-table cofactors support exact state merging. Neither is a general multi-output area-minimization theorem.

For local comparisons keep four objectives separate: (a) number of distinct gates in one shared DAG; (b) sum of separate output circuit sizes; (c) formula/tree size with no sharing; and (d) technology-mapped area/delay under a library or LUT size. A result for (d) does not imply a gate-count optimum for (a). Also distinguish output count, fan-in, gate fan-out, and number of repeated edges. Fan-out-free formula enumeration is a restriction of DAG synthesis, not an equivalent model.

## Established decomposition facts

### Ashenhurst–Curtis and cofactor classes

For a partition of variables into bound variables $X$ and free variables $Y$, construct the decomposition chart whose columns are the cofactors $f|_{X=a}$ (functions of $Y$). A simple disjoint decomposition $f(X,Y)=g(h(X),Y)$ exists exactly when there are at most two distinct columns; more generally $r$ distinct columns can be encoded by at most $\lceil\log_2 r\rceil$ Boolean auxiliary functions. Ashenhurst's primary theorem was stated for a fixed partition; Curtis generalizes the construction and develops systematic decomposition charts. Curtis explicitly notes the number of candidate partitions grows exponentially, so this is a structural characterization and enumeration method, not a polynomial-in-arity synthesis algorithm. Curtis, *A New Approach to the Design of Switching Circuits* (Van Nostrand, 1962), ch. 3, especially pp. 166–170; the full text restates the distinct-column criterion. The original Ashenhurst scan has now been reviewed directly; its Part I, vol. 29 metadata and theorem proof are recorded in the [primary-source audit](../reviews/ashenhurst-primary-source-audit.md). Stanion–Sechen (DAC 1995, pp. 193–198) also summarizes the theorem and multiple-auxiliary extension (full text, pp. 193–194).

Roth–Karp's cover/cube representation accommodates incompletely specified functions and avoids building full truth-table charts, but still searches variable partitions; Stanion–Sechen describe this antecedent and cite Roth–Karp. The key mathematical invariant is equality/compatibility of cofactors over free assignments. Do not conflate this *decomposition-chart column count* with the repository's frontier bound on distinct target residual cofactors: the latter is over provider patterns at a fixed processed-primary frontier in a circuit search and is bounded as a consequence of edge excess.

**Local implication.** Module contractions can expose a decomposition recursively, but Ashenhurst–Curtis only guarantees existence for a chosen partition and does not guarantee that any decomposition minimizes fan-in-two gate count. Curtis's text and Stanion–Sechen both caution that economical decomposition needs a cost-aware choice of partition/decomposition, not merely a low cofactor-class count.

### BDD cuts and DAG decomposition

Stanion and Sechen, “A Method for Finding Good Ashenhurst Decompositions and Its Application to FPGA Synthesis,” DAC 1995, pp. 193–198, use a BDD. Every BDD cut induces bound/free sets and a function decomposition; their algorithm implicitly represents/enumerates cut sets through a characteristic Boolean function and seeks a cut suited to decomposing a function into bounded-support LUT subfunctions. They emphasize that a DAG may have exponentially many cuts, so exhaustive cut enumeration is infeasible in general; their implicit representation is used to identify minimal cuts and optimize a LUT-oriented criterion. The method is structural and BDD-order dependent; it does not establish an FPT algorithm in local binary excess, nor a minimum arbitrary-gate DAG.

The closely related Lai–Pan–Pedram paper “OBDD-Based Function Decomposition: Algorithms and Implementation,” *IEEE Transactions on CAD* 15(8), 977–990 (1996), DOI 10.1109/43.511577, presents OBDD algorithms for disjunctive/nondisjunctive decompositions and common subfunction identification. It uses ordered BDDs as the function representation; BDD size and variable order affect practical complexity. Its application is LUT FPGA synthesis. This is direct cofactor/BDD prior art, but not a circuit-DAG treewidth or excess parameter result.

## Multi-output sharing

### Scholl–Molitor: common decomposition functions

Scholl and Molitor, “Communication Based FPGA Synthesis for Multi-Output Boolean Functions,” ASP-DAC 1995, pp. 279–287 (full conference paper reviewed; DOI not verified), define a vector function $f=(f_1,\dots,f_m):\{0,1\}^n\to\{0,1\}^m$. For a fixed input partition $X_1,X_2$, each output chart has a set of distinct row patterns. Encoding those patterns requires $r_k=\lceil\log_2 dr^{(k)}\rceil$ decomposition functions for output $k$. The Common Decomposition Functions problem (CDF) asks for shared functions on $X_1$ that can serve as part of optimal decompositions for several outputs. The paper presents a branch-and-bound formulation and an ROBDD implementation: cofactors correspond to chart rows; equivalence-preserving assignments collapse row classes, reducing the search space. Its algorithms identify common sublogic and then recursively decompose/map; experimental outputs include gate counts, runtime, delay/area for implementation flows. It does not prove global minimum gate count for unrestricted shared DAGs or a parameterized complexity bound. The paper's minimum is “optimal” with respect to the number of decomposition functions for the chosen partition, not globally optimal circuit gate count.

This provides a concrete antecedent for shared multi-output cofactors, but its decomposition-function wire count is a communication/interface measure. It must not be compared directly with local total gate count: auxiliary functions and composition functions still require implementation, and the reported quality depends on the FPGA/library mapping.

### Wurth–Eckl–Antreich: preferable functions and mapping

Wurth, Eckl, and Antreich, “Functional Multiple-Output Decomposition: Theory and an Implicit Algorithm,” DAC 1995, pp. 54–59, DOI 10.1109/DAC.1995.250063. The 1995 proceedings paper was located at abstract/metadata level. The detailed theorem review here uses the expanded journal article by Wurth, Schlichtmann, Eckl, and Antreich, “Functional Multiple-Output Decomposition with Application to Technology Mapping for Lookup Table-Based FPGAs,” *ACM Transactions on Design Automation of Electronic Systems* 4(3), 313–350 (July 1999), DOI 10.1145/315773.315783. The expanded paper's Sections 4–8 were reviewed. Theorem 5.1 (p. 326) says a vector function decomposes through a common subfunction set iff, for each output, some subset of size its codewidth induces a partition refining that output's compatibility partition. Theorem 5.2 (pp. 327–328) proves any nonconstructable assignment can be replaced by a constructable one without increasing the number of subfunctions. This justifies restricting the search to functions assembled from global compatibility classes, sufficient for an optimum in *number of decomposition subfunctions*. Their ROBDD-based implicit method combines common-subfunction extraction with FPGA technology mapping; experiments report area improvements. “Optimal” is with respect to this disjoint-decomposition interface measure, not unrestricted gate-count-minimal circuits. No polynomial-time bound for the complete synthesis flow was found; do not upgrade “efficient”/implicit experimental algorithm to such a bound without input-size analysis.

This and Scholl–Molitor demonstrate that optimizing outputs separately and hoping to share later can miss shared decompositions. They do not show that any particular local gate-sharing instance has an optimal common subfunction of those forms.

### General multi-output minimization hardness

Ilango–Loff–Oliveira, CCC 2020, established NP-hardness of multi-output circuit minimization under randomized many-one reductions (detailed in [synthesis/FPT prior-art review](synthesis-fpt.md)). This confirms that shared-output minimization is a distinct global optimization problem. It is a complexity result for scalable general instances, not a barrier to exact small-instance enumeration or local module contraction.

## DAGs, fan-out, and tree-size enumeration

Lee, Jiang, Mishchenko, and Brayton, “Enumeration of Minimum Fanout-Free Circuit Structures,” IWLS 2019 workshop paper (full text reviewed; persistent DOI/version metadata not found in this pass), distinguishes circuit complexity $C(f)$, counting two-input gates with internal fan-out allowed, from formula length $L(f)$, counting binary operators without sharing, and depth $D(f)$. With two-input AND/XOR and free inverters, they bottom-up enumerate minimum formula structures and all structurally different minima for every NPN class through five inputs, reproducing Knuth's gate-circuit minima for functions up to five inputs. Their enumeration is explicitly for $L(f)$; they note that applying ABC afterward may discover sharing and reduce from $L(f)$ toward $C(f)$. Thus it is finite complete coverage for a formula model and small arities, not a general minimum-DAG enumeration theorem.

Carmosino–Dang–Jackman, STACS 2026, “Simple Circuit Extensions for XOR in PTIME” (reviewed in [synthesis/FPT prior-art review](synthesis-fpt.md)), gives more relevant bounded-fanout structural prior art: for their simple-extension problem, linear base circuit complexity implies constant maximum fan-out in optimum base circuits, and normalized optimum base templates are efficiently enumerable under their theorem's conditions. The hypotheses and extension decision problem matter: this does not imply a bound on fan-out of arbitrary minimum circuits or FPT in edge excess for arbitrary functions.

### Why gate excess is not fan-out or treewidth

For a connected, trimmed, single-output fan-in-two DAG with $m$ essential primary inputs and $B$ binary gates, the local note uses $e=B-m+1$. This total repeat/edge budget bounds the number of repeated wires after tree expansion, but not maximum fan-out of an individual gate by itself; one provider may feed many uses, with those occurrences charged to the total excess. Conversely, bounded fan-out alone does not bound total circuit size or the number of gates. Formula size $L(f)$, DAG size $C(f)$, maximum gate fan-out, and treewidth/pathwidth of an underlying graph are different parameters. No reviewed source supplied an exact synthesis theorem parameterized by the repository's $e$ or by DAG treewidth.

## Correctness, publication, and novelty ledger

| Result | Mathematical status | Publication status | Relation to local work |
|---|---|---|---|
| Ashenhurst–Curtis distinct-column criterion | Established structural characterization; cost optimality does not follow | Classic published result; Ashenhurst original theorem/proof and Curtis extension full text reviewed | Useful local cofactor lemma/base cases; chosen partition and representation matter |
| BDD/ROBDD cut decomposition | Established algorithmic synthesis methods; worst-case cut/BDD growth caveats apply | DAC 1995 and IEEE TCAD 1996 papers | Adjacent to cofactor/frontier and regional decomposition; FPGA objective differs |
| CDF/common preferable functions | Established multi-output decomposition algorithms, empirically useful for FPGA area | ASP-DAC/DAC 1995 proceedings | Shared-cofactor antecedent; not unrestricted minimum-gate DAG theorem |
| Fanout-free structural enumeration | Exact finite results for small arity under formula metric | IWLS 2019 workshop paper; DOI/version unresolved here | Independent finite checks and formula upper bounds, not arbitrary sharing or low-excess FPT |
| Local module pair/peel transformations | Internal theorem/Lean proof under the local basis and hypotheses; no matching external theorem identified in this review | Unpublished repository research | Potentially reusable exact reductions; external decomposition literature is broader but does not prove the local one-gate identity |

## Actionable opportunities

1. **Formalize a shared-module criterion.** Given several outputs and a proposed common subfunction $h$, specify its interface (support, polarity, fan-out cost) and prove exactly when contracting it preserves each output and decreases total distinct-gate count. Existing CDF methods suggest candidates but not a global optimum argument.
2. **Use cofactor equivalence before synthesis.** For each candidate input partition, canonicalize equal residual cofactors and search only encodings of the quotient classes. Prove the map back to a circuit and charge the cost of composition gates; do not use interface bit count as total circuit cost.
3. **Relate frontier states to candidate graph decompositions.** The local multigraph identity gives maximum fan-out at most $e+1$ and treewidth at most $e+1$, while pathwidth is unbounded at $e=0$; see the [DAG parameter audit](../reviews/circuit-dag-parameter-equivalence-audit.md). Determine whether a treewidth-based DP on a *given candidate* can be combined with cofactor states without enumerating labeled topologies.
4. **Compare deterministic module contraction with decomposition search.** Characterize whether a local raw-pair/canalizing module is a special case of an Ashenhurst–Curtis partition, then identify the extra conditions that yield the exact one-gate savings in the repository proof.
5. **Build shared-output exact synthesis tests.** For two to four small outputs, compare one joint DAG encoding with independent per-output minima and post-hoc common-cofactor extraction. Keep a reference count of distinct gates and verify every output truth table.

## Search and review ledger

- Reviewed local definitions: `sat-search/NOTES_SIGNED_MODULES.md`, `sat-search/NOTES_COMPLETE_FRONTIER.md`, and existing `knowledge/papers/synthesis-fpt.md`.
- Full texts reviewed: Curtis (1962) chapter 3; Stanion–Sechen DAC 1995; Scholl–Molitor ASP-DAC 1995; Wurth–Schlichtmann–Eckl–Antreich TODAES 1999 expanded article; Lee–Jiang–Mishchenko–Brayton IWLS 2019. Wurth et al. DAC 1995 and Lai–Pan–Pedram TCAD 1996 were reviewed at abstract/metadata level only.
- Ashenhurst (1959) original scan and proof of the fixed-partition theorem were reviewed directly; bibliographic part/volume ambiguity is resolved in the audit. Roth–Karp original full proof not reviewed; later papers' descriptions only.
- Search trails: citations in Curtis and Stanion–Sechen to Ashenhurst and Roth–Karp; Scholl–Molitor and Wurth et al. follow the same Ashenhurst/Curtis/Roth–Karp decomposition lineage; Lee et al. cite Knuth's formula/DAG metrics and small-function exact minima. No theorem-level result on arbitrary DAG treewidth/excess was found in this bounded pass.
