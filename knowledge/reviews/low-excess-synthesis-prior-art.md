# Low-excess Boolean circuit synthesis: prior art and graph-parameter audit

*Reviewed 2026-12-01. Question: does prior work give exact minimum circuit synthesis parameterized by the repository's binary excess (e=B-m+1), or an exhaustive structural classification through e=3? Search covers circuit/graph excess terminology, cycle rank, feedback-edge number, read-once and read-k formulae, fan-out-free enumeration, circuit-width compilation, and recent bounded-fanout structural algorithms. Primary full text reviewed for Lee et al. (IWLS 2019) and Carmosino–Dang–Jackman (STACS 2026); Knuth was checked through bibliographic records and its citation/statement in Lee et al., not through full-text theorem review.*

## Local parameter, exactly stated

The repository's [complete-frontier note](../../sat-search/NOTES_COMPLETE_FRONTIER.md) studies a **complete explicit truth table** on m essential declared inputs, a connected trimmed single-output fan-in-two AND/OR circuit, and binary-gate count B. It defines

\[
e=B-m+1,
\]

so the binary size is (m-1+e). The signed extension separately counts q unary NOT gates; the total is (m-1+e+q). Its frontier argument cuts at repeated wire uses, represents each region as a read-once tree, and tracks residual target cofactors over the remaining primary variables and live provider-use patterns. The note proves an algorithmic bound (g(s)L^{O(1)}), with (L=2^m) and (s=e) or signed overhead under the stated complete-function assumptions. Its input length is the explicit truth-table length: the algorithm is polynomial in L for fixed s, not polynomial in m.

The parameter has a precise graph identity, not merely an analogy. Form the **undirected multigraph** of a connected, trimmed circuit with the m primary-input vertices and B binary-gate vertices; each of the two operand occurrences of every gate is an edge, with parallel edges retained if both fanins read the same source. Then (|V|=m+B), (|E|=2B), and the connected cycle rank (cyclomatic number) is

\[
|E|-|V|+1=2B-(m+B)+1=B-m+1=e.
\]

Equivalently, because every non-output vertex has at least one outgoing use and the output has none, e equals the sum over sources of (max(0,\mathrm{fanout}(v)-1)). This derivation depends on the exact graph convention above: count input occurrences as edges, retain parallel edges, omit a separate output-sink vertex (or add its one edge and vertex together), and require all gates/inputs to be live and connected. It is not the **directed cycle rank** used for digraphs; the circuit DAG has directed cycle rank zero by definition. Here the relevant measure is the undirected multigraph cycle-space dimension / feedback-edge-set size.

This graph identity explains what e controls: a candidate topology is a tree plus e independent extra edges, equivalently e units of surplus fan-out. It bounds maximum fan-out by e+1, though this is not a uniform constant as e varies: one source may consume all e surplus units. It also does not bound gate count, since B=m-1+e grows with m. Standard graph decompositions for an already given graph with cycle rank e can exploit that small graph parameter; that alone does not synthesize a graph whose labels and wiring are unknown.

## Exact prior art located

### Exhaustive small-function enumeration is a different axis

Siang-Yun Lee, Jie-Hong R. Jiang, Alan Mishchenko, and Robert Brayton, “Enumeration of Minimum Fanout-Free Circuit Structures,” IWLS 2019 workshop paper, full paper at the URL in the source ledger (no DOI located in this pass). Section 2 distinguishes combinational circuit complexity (C(f)), which allows internal multiple fanouts, from formula length (L(f)), which forbids gate sharing, and depth (D(f)) (pp. 1–2). Their main bottom-up algorithm and library enumerate (L(f)) and (D(f)) structures for NPN classes through five inputs (Sections 3–4, pp. 2–5); every minimum formula has minimum subformulae, giving optimal substructure. They report the complete counts/library for all NPN classes through arity five and independently verify Knuth's published small-arity size data. When they run ABC on fanout-free results, ABC can detect sharing and move (L(f)) toward (C(f)); that is a follow-on optimization, not enumeration of all DAG minima (Sec. 4, p. 4).

Knuth's *The Art of Computer Programming*, Vol. 4, Section 7.1.2, “Boolean Evaluation” (Pearson, 2015; cited as the source of minimum circuit size data by Lee et al.) is relevant finite-arity prior art for the unrestricted C(f) values. This pass did not read Knuth's full section. Neither the Knuth finite arity census nor Lee et al.'s formula-structure enumeration is a theorem parameterized by e with unbounded m, and neither gives a classification of all e=0,1,2,3 circuit cores for arbitrary m. The title “fanout-free circuit” must not obscure Lee et al.'s explicit distinction between L(f) and C(f).

### Bounded-fanout FPT for a simple-extension problem

Marco Carmosino, Ngu Dang, and Tim Jackman, “Simple Circuit Extensions for XOR in PTIME,” STACS 2026, LIPIcs 364, Article 23, pp. 23:1–23:20, DOI 10.4230/LIPIcs.STACS.2026.23. The journal full version's Main Result (Sec. 1.1; proof/algorithm Sec. 4) gives polynomial-time solvability of the **f-Simple Extension** problem when the base f has linear circuit complexity, polynomially many efficiently enumerable normalized optimal base circuits up to isomorphism/input permutations, and constant maximum fan-out in every such optimum. Their general solver's parameter dependence is bounded in terms of the number of base optima, their maximum fan-out, and base size (Sec. 4, especially pp. 13–18). They characterize optimal XOR circuits in their De Morgan basis and conclude XOR-simple extension is in P (Sec. 3–4).

This is a useful example of structural characterization plus bounded fan-out making a meta-complexity search tractable. Its input is a total truth table of a proposed simple extension and a fixed base function, with a prescribed exact size increase and a restriction (“key”) recovering the base. It is **not** minimum-size synthesis for arbitrary complete functions and does not parameterize by (B-m+1). Constant fan-out of an optimum is a hypothesis for the general result, not a consequence of small e. It also should not be confused with the earlier partial (f)-Simple Extension hardness reduction, which the STACS paper reviews in its Sec. 2; see the repository's MCSP prior-art note.

### General circuit minimization and generic topology enumeration

Kabanets–Cai, “Circuit Minimization Problem,” ECCC TR99-045 (1999), with an extended abstract at STOC 2000, pp. 73–79, DOI 10.1145/335305.335314, defines MCSP from a truth table and size threshold and studies its meta-complexity/barriers, not a low-excess algorithm. Generic fixed-size exact-synthesis or topology enumeration can enumerate circuits with a size budget B, but the usual direct choice of fanins among m+B signals has a factor roughly ((m+B)^{2B}). Substituting (B=m-1+e) does not give (g(e)\,L^{O(1)}) with a fixed polynomial exponent in (L=2^m): the dependence includes (m^{\Theta(m)}=2^{\Theta(m\log m)}). Parameterization by total B and parameterization by excess e therefore differ materially. I did not locate a published bound converting this generic enumeration into fixed-parameter time in e.

## Parameter-name collisions and width methods

The literature's directed **cycle rank** is an inductive digraph recursion (DAG rank zero; recursively delete vertices inside strongly connected components). Every circuit DAG has value zero under that directed definition, so it cannot stand in for local e. “Circuit rank,” “cyclomatic number,” and “feedback edge set size” for the underlying undirected multigraph are the relevant aliases after the stated edge-count derivation. Ordinary treewidth/pathwidth, clique-width, and maximum fan-out are related but distinct parameters.

Existing primary width results in [the parameterized-structure review](../papers/circuit-parameterized-structure.md) take a circuit/CNF/DNF as input and compile it into a restricted representation, or lower-bound representation size. They do not search over all unknown candidate DAGs of cost (m-1+e). The local identity gives a feedback edge set of size e. Deleting one endpoint from each of the e non-tree edges leaves a forest, so the underlying undirected graph has a feedback vertex set of size at most e and treewidth at most (e+1). This tightens the earlier, safe but loose (2e+1) corollary recorded in the prior review; see [the circuit-DAG parameter audit](circuit-dag-parameter-equivalence-audit.md) for the derivation and scope. This is a graph bound, not a reviewed circuit-synthesis theorem. A dynamic program on a **candidate** low-e graph may verify or compile it in parameterized time, but a complete-table synthesis algorithm still must handle the number of possible topologies/input labels and the target's semantic cofactors.

## Comparison with local algorithms and status

The repository's [signed-module and low-excess note](../../sat-search/NOTES_SIGNED_MODULES.md) has a finite exact ladder:

- Module contraction/peeling removes one essential input and one binary gate with exact minimum identity in the monotone and counted-NOT Lean models, under the stated hypotheses.
- Excess 0 is the read-once boundary; dedicated one-sharing and two-sharing solvers decide e≤1 and e=2 on complete reduced cores. Corpus counts are finite evidence, not a theorem about every input.
- The e=3 `solve3` ordered-quotient reconstruction claims exhaustive decisions for complete, fully reduced monotone and free-NOT cores by enumerating repeated-primary and shared-internal layouts. Its notes explicitly mark this class-enumeration claim as a prototype, checked against small exhaustive oracles (4-input monotone and 3-input free-NOT), not formally proved. The finite 7-input examples and corpus decisions do not upgrade that proof grade.
- Saturated monotone cuts are marked deferred in the local note because their dependencies are absent. Their conclusions apply only to circuits respecting a chosen cut unless a separate theorem forces that cut. Do not cite saturation as a completed unrestricted classification.

The complete-frontier (g(e)L^{O(1)}) theorem is stronger in parameterized scope than the finite e≤3 ladder but has a complete-table input and region/cofactor-state construction. The low-excess ladder supplies useful explicit structural normal forms and fast small-e solving, but its e=3 exhaustiveness remains at prototype status. Neither Lee/Knuth small-arity results nor STACS 2026 simple-extension FPT subsumes either local claim. Conversely, the local work does not yet establish a general FPT theorem for partial truth tables, multiple outputs, arbitrary gate bases, or unrestricted circuit inputs.

## Search verdict and research opportunities

**Bounded no-match verdict.** In the primary sources and terminology checked here—MCSP/circuit minimization, fanout-free minimum-formula enumeration, read-once/read-k formula searches, Boolean/simple-extension circuit algorithms, and undirected cycle-rank/feedback-edge terminology—I found no published theorem giving exact minimum fan-in-two AND/OR(/NOT) synthesis from complete truth tables in (g(e)L^{O(1)}) time for (e=B-m+1), and no unbounded-arity exhaustive classification of all minimum cores at e≤3. This is a bounded search verdict, not evidence of originality or exhaustive coverage. Existing knowledge-compilation results for an already given low-width circuit and small-arity finite catalogs are expressly outside that claim.

1. **Formalize the graph identity.** Prove in the repository's circuit graph model that e is both the multigraph cycle rank and total fan-out surplus, including repeated same-source fanins and the output convention. Add the feedback-edge/treewidth corollary only with a declared graph convention.
2. **Use e as a topology parameter without enumerating labels naively.** Search for a canonical decomposition of an undirected graph into a spanning tree plus e chords, then derive a truth-table state quotient that avoids (m!) labeling blowup. The complete-frontier residual-cofactor invariant is a likely semantic complement to a graph-topology DP.
3. **Review the e=3 claim independently.** Treat the quotient class list as a proof obligation: establish that every connected trimmed fan-in-two circuit of cycle rank at most three contracts/isomorphs into one enumerated ordered quotient, for both monotone and free-NOT cost conventions. Small-oracle agreement is testing, not that proof.
4. **Separate cycle rank from fan-out cap.** A source with fanout (e+1) is permitted. Any transfer from constant-fanout simple-extension algorithms needs an explicit split/gadget reduction and a bound on added gates/parameter.
5. **Keep partial specifications separate.** The local frontier theorem relies on complete cofactor slots being reachable. The partial MCSP/Simple Extension literature has different promise semantics and must be compared via reductions, not a shared “small sharing” label.

## Source coverage ledger

| Source | Review | Use/limitation |
|---|---|---|
| Lee, Jiang, Mishchenko, Brayton (IWLS 2019) | Full primary text, especially definitions and Sections 3–5 | Exact small-arity formula-length (L(f)) structures; sharing allowed in (C(f)) is explicitly a different measure. |
| Knuth, TAOCP Vol. 4 §7.1.2 (2015) | Bibliographic and citation-chain review via primary Lee et al.; full section not read | Established finite-arity circuit-size source per Lee et al.; no theorem extracted independently here. |
| Carmosino, Dang, Jackman (STACS 2026) | Full proceedings HTML, Main Result and Sections 2–4 | FPT simple-extension result with structural hypotheses; not arbitrary MCSP optimization or e-parameterization. |
| Kabanets–Cai (ECCC 1999 / STOC 2000) | ECCC primary report sections read; proceedings metadata verified | Establishes general MCSP framing/barriers, not a low-excess FPT algorithm. |
| Repository local notes | Definitions and relevant proof/status sections read | Local frontier theorem, module identities, e≤3 prototype ladder, and deferred saturation kept at their stated evidence grades. |

*Queries included: “circuit excess Boolean circuit synthesis,” “size above read-once baseline,” “bounded repeated edges circuit synthesis,” “minimum circuit parameterized by B−n,” “cycle rank Boolean circuit DAG,” “cyclomatic number logic synthesis,” “feedback edge number circuit synthesis,” “exact minimum fanout-free Boolean circuit enumeration,” and “bounded sharing Boolean circuit exact synthesis.” Search was bounded to the listed source families and the repository's existing width/decomposition reviews.*
