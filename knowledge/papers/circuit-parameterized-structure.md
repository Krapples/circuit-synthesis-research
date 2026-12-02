# Parameterized structure in Boolean circuits: width, sharing, and cofactor frontiers

*Research review: 2026-12-01. Focus: parameters on circuit DAGs and target functions, knowledge-compilation width results, formula/DAG distinctions, and exact local frontier semantics. This is a parameterized-structure audit, not a general MCSP survey.*

## Local target contracts

The local complete-frontier theorem concerns a completely specified truth table of length $L=2^m$, where the nonconstant target has all $m$ declared primary inputs essential. The model is a connected, trimmed, single-output fan-in-two AND/OR DAG; the monotone cost counts binary gates. If $B$ is the number of binary gates, then $e=B-m+1$ is the local excess/read parameter and the total is $m-1+e$. The signed extension counts $q$ unary NOT gates separately, with total $m-1+e+q$ and parameter overhead $s=e+q$ (monotone: $s=e$). The established local algorithmic claim is $g(s)L^{O(1)}$, with exponent independent of $s$.

Its proof cuts repeated wires into read-once regions and carries reachable provider patterns, use multiplicities, and target residual cofactors across a frontier. For each fixed processed-primary set, at most $2^s$ distinct target cofactors survive; at most $s$ provider bits and $2s$ repeated-port occurrences are live. This is a derived state bound, not a separate parameter theorem. The complete-table assumption is used to rule out unreachable selector slots; local sparse partial-function hardness therefore cannot be handled by silently reusing the complete-frontier argument.

The local signed-module note is a different tool: exact AND/OR pair contraction and canalizing-input peeling reduce input count and binary-gate count by one under stated hypotheses, including a Lean-proved minimum equivalence for the local basis. Its free-NOT model counts binary gates and treats NOT as free; its counted-NOT model charges each unary gate. Neither parameterization should be identified with treewidth, fan-out, cofactor diversity, formula size, or multi-output sharing.

## What published graph-width theorems actually establish

### Treewidth and pathwidth for compilation, not minimization

Amarilli, Capelli, Monet, and Senellart, “Connecting Knowledge Compilation Classes and Width Parameters,” *Theory of Computing Systems* 64(5), 861–914 (2020), DOI 10.1007/s00224-019-09930-2; extended full text arXiv:1811.02944 (with an earlier ICDT 2018 version by Amarilli, Monet, and Senellart). Full extended-text definitions and theorem sections were reviewed. A circuit here is a DAG with variable, NOT, OR, AND gates; its circuit treewidth is the treewidth of its underlying gate/wire graph, and $|C|$ is wire count (paper §2). Their Theorem 4.2 constructs an equivalent d-SDNNF from a circuit and a width-$k$ decomposition in $|C| f(k)$ time for singly exponential $f(k)$; bounded-pathwidth circuits similarly compile to uOBDDs. This gives FPT compilation of an already specified circuit into a query-friendly representation, not FPT synthesis/minimum circuit size from a truth table.

The paper also proves representation lower bounds for *monotone CNF/DNF formulas*: for clause arity $a$ and variable occurrence degree $d$ bounded, OBDD widths are $2^{\Omega(pw(\varphi)/(a^3d^2))}$, and d-SDNNF/SDNNF sizes are $2^{\Omega(tw(\varphi)/(a^3d^2))}$ in the corresponding DNF/CNF polarity (Theorems 15 and 25 of the conference version; equivalent results in the journal version). These lower bounds concern compiling a formula into restricted circuit classes, not arbitrary AND/OR/NOT circuit gate count. They show why the graph whose width is measured and the target representation must be stated explicitly.

The conference paper “Connecting Width and Structure in Knowledge Compilation,” ICDT 2018, DOI 10.4230/LIPIcs.ICDT.2018.6, is a 3-author shorter version. Its theorem 5 gives the constructive width-to-d-SDNNF upper bound; theorem 15 and theorem 25 give pathwidth/treewidth lower bounds for monotone formulas. The expanded 4-author arXiv/journal version adds the broader structural presentation. Treat publication history as versions of the same research line, not independent results.

Razgon and Petke, “Cliquewidth and Knowledge Compilation,” SAT 2013, LNCS 7962, pp. 335–350, DOI 10.1007/978-3-642-39071-5_25, reviewed from proceedings PDF and metadata. For a given Boolean circuit $Z$ of clique-width $k$ (clique-width of its directed circuit DAG), they construct an equivalent circuit $Z^*$ with treewidth at most $18k+2$ and at most $4|Z|$ gates. They then compile it to a DNNF of size and runtime $O(9^{18k}k^2|Z|)$ (notation as printed; exponential dependence is the relevant guarantee). This is a representation-preserving transformation of a *given* circuit. It is neither an optimality theorem nor a minimum-DAG synthesis algorithm. The result is useful if a candidate circuit has low clique-width and one wants model counting/query operations.

Capelli, Choi, Mengel, Muñoz, and Van den Broeck, “A Canonical Generalization of OBDD,” SAT 2026, LIPIcs 377, Article 10, pp. 10:1–10:19, DOI 10.4230/LIPIcs.SAT.2026.10, full text reviewed. Their Tree Decision Diagrams (TDDs) generalize OBDDs using a vtree. Theorem 18 states that a Boolean circuit $C$ of treewidth $k$ can be compiled, given a tree decomposition, into a vtree $T$ and a TDD of width $2^{O(k)}$ computing the same function in time $2^{O(k)}|X||C|$. Theorem 17 bounds factor width by $3^{k+2}$. Again, the circuit is the input representation and the output is a canonical/structured compilation, not minimum Boolean circuit synthesis. It improves the knowledge-compilation representation frontier and is relevant for verifier/state-representation ideas, but does not subsume local excess-FPT.

### Other notions of width are not interchangeable

Treewidth of the underlying undirected circuit graph measures separators of a *given* circuit. Pathwidth imposes a linear separator order and is stronger. Clique-width controls graph construction by labels and can remain bounded when treewidth is large; in Boolean function representation, Razgon–Petke show a constant-factor gate-count treewidth conversion, which is a model-specific special fact. OBDD width counts nodes per variable layer and depends strongly on a chosen variable order. SDNNF width depends on a vtree and a circuit-to-vtree mapping. Formula read-$k$ counts occurrences in a formula/tree; maximum gate fan-out counts outgoing uses in a DAG. Local excess counts total repeated reads relative to the essential-input tree floor. None can be substituted for another without an explicit structural reduction and gate-cost bound.

The title “On the Complexity of the Circuit Width Problem” (TQC 2026) is a false friend for this Boolean-synthesis question: the paper's wires, polynomial, and Hadamard/CZ/CCZ operations are quantum-circuit width; it does not give Boolean circuit-DAG-width synthesis. It was excluded from the Boolean theorem registry.

## Parameter-by-parameter comparison

| Parameter/objective | What is bounded | Typical established result found here | Relationship to local complete-frontier / modules |
|---|---|---|---|
| Binary excess $e=B-m+1$ | Number of extra binary reads over a tree circuit, after exact local support and connectivity assumptions | Local complete-table algorithm $g(e)L^{O(1)}$; no matching external theorem found in this pass | Local parameter is sharply model-specific; do not rename it treewidth or fan-out |
| Counted signed overhead $e+q$ | Binary excess plus counted NOTs | Local signed frontier algorithm | Free-NOT minima are distinct and cannot be compared numerically to counted-NOT totals |
| Maximum internal fan-out | Outdegree of each gate in a given DAG | Bounded fan-out appears as a hypothesis/structural consequence in constrained circuit-extension results, not general minimization | Does not bound total repeated reads without total-size/degree conditions |
| Circuit treewidth/pathwidth | Separator width of a given DAG's underlying graph | Compile existing circuits to d-SDNNF/TDD or uOBDD in singly exponential width times polynomial/linear input size | Algorithmic compilation, not searching over candidate circuits or minimizing their gate count |
| Formula size $L(f)$ | Binary gates in a tree/no sharing | Exhaustive finite enumeration through five inputs in the reviewed formula source; knowledge compilation results use other restricted classes | Formula lower/upper bounds transfer to DAG only with proven unsharing/fan-out loss |
| Residual cofactor diversity | Number of target cofactors at a frontier per fixed processed-primary set | Local proof bounds it by $2^e$ | Derived from the local excess and complete semantics, not independent literature parameterization |
| Multi-output shared subfunctions | Interface functions common to several outputs under a variable partition | Classical decomposition and FPGA mapping algorithms minimize interface/subfunction counts or mapped area | Distinct objective from single-output $e$ and total distinct-gate optimum |

## Complete versus partial specifications; decision versus optimization

The local frontier takes a complete explicit truth table. Its runtime is polynomial in $L=2^m$ for fixed excess, which is exponential in arity but appropriate to explicit-table input. A sparse partial table has a different input length and admits local NP-hardness at zero sharing; the complete-frontier theorem cannot be read as an algorithm for partial labels. By contrast, the knowledge-compilation papers take a circuit, CNF, or DNF as input and construct a different representation, often for counting, enumeration, or query answering. Their FPT parameter is width of that supplied representation, not an unknown optimum circuit's excess. The local low-excess exact ladder is a decision/optimization procedure for complete fully reduced single-output cores at fixed tiny excess values; it is not an asymptotic result about unrestricted instances. The one-gate module equivalences preserve optimal size under their exact hypotheses and can be used before frontier/ladder solving.

## Search conclusion and actionable mathematics

No primary theorem located in this pass gives FPT exact minimum fan-in-two AND/OR(/NOT) circuit synthesis from complete truth tables parameterized by $B-m+1$, nor an equivalent theorem using “excess reads,” “size above the read-once baseline,” or a bounded repeated-edge budget. This is a bounded search result, not a novelty proof. The reviewed width papers establish strong adjacent results but solve different tasks: compile an already supplied bounded-width circuit, or lower-bound restricted compilations of structured formulas.

1. Formalize the graph accounting lemma connecting a connected trimmed binary DAG's $B-m+1$ to repeated-use ports; state whether edges from primary inputs, internal gates, constants, and output are counted.
2. Test the conjecture that $e$ bounds a useful width of the circuit's *underlying graph* after tree expansion and port suppression. If true, identify the exact decomposition-width notion and conversion overhead; if false, retain cofactor frontier width as the distinct parameter.
3. Explore DP on a graph decomposition of a *candidate* circuit only if synthesis can guess/certify a compatible decomposition without adding a second uncontrolled parameter. Current knowledge-compilation results do not solve this existential search.
4. For bounded-fanout circuits, derive explicit unsharing upper bounds (formula size versus DAG size) in terms of depth and maximum fan-out; do not assume constant fan-out from low excess without proof.
5. Reuse d-SDNNF/TDD conversion as an independent equivalence/counting verifier for generated candidates when graph width is small; this verifies semantics, not optimality.

### Formula shrinkage after bounded-excess unfolding

Tal's FOCS 2014 Theorem 1.2 (full ECCC text reviewed; see the [bounded-DAG literature batch](../reviews/bounded-dag-literature-batch.md)) gives expected De Morgan formula leaf size $O(p^2L+p\sqrt L)$ after a $p$-random restriction of a formula with $L$ leaves. It is not a DAG gate-count theorem. For a trimmed connected single-output fan-in-two circuit with $m$ essential inputs, $B$ binary gates and binary excess $e=B-m+1$, an elementary cycle-space argument bounds the number of directed paths from any vertex to the output by $2^e$. Unfolding each path therefore gives a formula of size $O((m+B+q)2^e)$, with $q$ charged NOT gates (omit $q$ when NOT is free). Consequently, for a fixed witness,

$$\mathbb E[D_{\min}(f|_\rho)] = O\!\left(p^2(m+B+q)2^e+p\sqrt{(m+B+q)2^e}\right).$$

This is a derived transfer bound, not a Tal theorem for DAGs, and it pays an explicit exponential unsharing cost. Restrictions may change support and the excess of the resulting minimum circuit. No native DAG shrinkage exponent or excess-sensitive complete-table synthesis consequence follows.

## Citation and search ledger

- Local definitions reviewed: `sat-search/NOTES_COMPLETE_FRONTIER.md` (complete-table FPT proof and edge excess), `sat-search/NOTES_SIGNED_MODULES.md` (monotone, free-NOT, counted-NOT models and module identities), and `knowledge/papers/synthesis-fpt.md` (partial/complete boundary and bounded-fanout extension prior art).
- Full texts reviewed: Amarilli et al. extended knowledge-compilation article (arXiv:1811.02944; theorem sections 4, 7, 8; definitions §2); Razgon–Petke SAT 2013; Capelli et al. SAT 2026 (Theorems 16–19 and circuit treewidth section). Metadata/theorem sections also checked against the ICDT 2018 proceedings record.
- Search terms: “circuit excess Boolean circuit FPT,” “size above read-once baseline,” “bounded repeated edges circuit synthesis,” “Boolean circuit minimization treewidth pathwidth,” “treewidth circuit compilation d-SDNNF,” “cliquewidth knowledge compilation,” and “Boolean circuit DAG parameterized synthesis.”
- No theorem-level Boolean result found for arbitrary minimum gate synthesis parameterized by edge excess or fan-out. Quantum `CircuitWidth` results were excluded as different gate models. Separate local graph-separator results in archived SAT-encoding notes concern lower bounds for a fixed language/function and do not establish an algorithmic FPT synthesis result.
