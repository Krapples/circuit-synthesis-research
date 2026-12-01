# Circuit DAG parameter-equivalence audit

**Review date:** 2026-12-01
**Scope:** graph parameters for a fixed Boolean circuit DAG versus the repository's excess parameter and complete-table synthesis algorithm. This batch audits implications and model conventions; it does not redo the prior source summaries in [circuit-parameterized-structure.md](../papers/circuit-parameterized-structure.md) or [low-excess-synthesis-prior-art.md](low-excess-synthesis-prior-art.md).

## Local circuit and algorithm being compared

The local complete-frontier result takes a complete truth table of length $L=2^m$ with all $m$ declared inputs essential, and a connected trimmed single-output fan-in-two AND/OR circuit. If $B$ is its binary gate count, the local parameter is $e=B-m+1$; the circuit size is $m-1+e$. The signed variant separately charges $q$ unary NOT gates and has overhead $s=e+q$. The local note claims $g(s)L^{O(1)}$ time for complete tables, with the polynomial exponent independent of $s$ (`sat-search/NOTES_COMPLETE_FRONTIER.md:5-45`). Its proof cuts at repeated uses, treats resulting regions as read-once trees, and stores cofactor/provider information at frontiers. Partial specifications are outside that claim.

This is optimization over an **unknown** circuit topology. By contrast, the width and graph-algorithm papers reviewed below take a circuit or graph as input, frequently including its tree decomposition or clique decomposition. Their fixed-topology compilation or analysis result does not itself enumerate all candidate minimum circuits.

## Exact graph identity for local excess

Use this local incidence convention: make one vertex for each of the $m$ essential primary inputs and $B$ binary gates. For each of the two operand occurrences of each gate, put a directed wire from its source vertex to the gate vertex. Retain parallel edges if the gate reads the same source twice. Include only live vertices in the output cone; the designated output is one of these vertices and has no outgoing use in the trimmed graph. Ignore NOTs for binary excess, or first use the local binary-gate skeleton in the signed model.

There are $V=m+B$ vertices and $E=2B$ wire-occurrence edges. The underlying undirected multigraph is connected. Its cyclomatic number (also the minimum feedback-edge-set size) is

$$E-V+1=2B-(m+B)+1=B-m+1=e.$$

There is a second exact identity. Let $d^+(v)$ be the number of operand uses of vertex $v$. Every non-output vertex has at least one outgoing use; the output vertex has none. Therefore

$$\sum_v \max(0,d^+(v)-1)=\sum_v d^+(v)-(V-1)=2B-(m+B-1)=e.$$

Thus $e$ is exactly the **total fan-out surplus** over one use per non-output source, as well as the undirected multigraph cycle rank and feedback-edge-set number. This equality depends on the stated trimming, connectedness, binary fan-in, and output convention. Untrimmed dead gates, multiple outputs, gate constants, or counting a separate output sink require adjustment. The DAG's *directed* cycle rank is zero for every circuit DAG and is not this $e$.

### Consequences that do follow

- A spanning tree has exactly $e$ non-tree edges. Removing those $e$ edges yields a forest, so the feedback-edge-set number is exactly $e$.
- Choose one endpoint of each non-tree edge and delete the union of chosen endpoints. At most $e$ vertices are deleted, and all remaining edges lie in the spanning tree. This is a feedback vertex set of size at most $e$.
- A graph with a feedback vertex set of size $k$ has treewidth at most $k+1$: put the feedback set in every bag and attach a width-one decomposition of the remaining forest. Consequently the local circuit's underlying undirected treewidth is at most $e+1$. For $e=0$ it is a tree and has treewidth one (except the one-vertex degenerate convention, whose treewidth is zero).
- Each non-output vertex's fan-out surplus is at most the total surplus, so maximum fan-out is at most $e+1$ under this convention.
- For undirected graph clique-width, the treewidth bound implies a clique-width bound that is a function of $e$ by standard treewidth-to-clique-width inequalities. This does not assert a bound for every directed clique-width definition or preserve circuit gate labels/orientation automatically.

The previous [low-excess prior-art audit](low-excess-synthesis-prior-art.md) gave a weaker treewidth corollary $2e+1$ by deleting both endpoints of each extra edge. That inequality was safe but unnecessarily loose: one endpoint per chord suffices, giving $e+1$. No theorem from that prior audit is invalidated beyond tightening this elementary corollary.

### Consequences that do not follow

- **Pathwidth is not bounded by $e$.** Full binary formula trees have $e=0$ and treewidth one, while complete binary trees have unbounded pathwidth as height grows. Treewidth one does not force a path-like decomposition.
- **Tree-depth is not bounded by $e$.** The same $e=0$ family has unbounded tree-depth as its height grows. A formula can also have linear directed depth in its number of gates while retaining $e=0$.
- **Directed cycle rank is not bounded by or informative about $e$.** It is identically zero on DAGs, even when the underlying undirected graph has many surplus edges.
- **Fan-out is not an independent fixed constant from the parameter.** It is bounded by $e+1$, hence by a function of the parameter; an algorithm whose polynomial degree or hidden constants depend on this fan-out is not automatically FPT in $e$.
- The graph bound does not bound $B$ in terms of $e$ alone: $B=m-1+e$ still grows with the number of essential inputs.

## Test against complete-table FPT

The graph implications are useful for candidate-circuit processing, but are not a proof of the local FPT synthesis theorem and do not replace its cofactor argument.

1. **Known-candidate task:** given a particular circuit and a width decomposition of its underlying graph, graph algorithms can compile/evaluate/analyze that representation. The local truth table is explicit, so one can always evaluate a candidate on all $L$ rows in $O(BL)$ time; a graph decomposition may help with related queries or representation conversion.
2. **Unknown-topology synthesis task:** the algorithm must decide whether *some* circuit in the budget realizes the whole table. A treewidth bound on each witness does not supply its topology, variable-to-leaf assignment, gate labels, or cofactor states. A candidate graph decomposition is additional existential structure.
3. **Naive enumeration check at $e=0$:** even the formula case has many rooted binary tree shapes and input-label assignments. Enumerating labeled leaf assignments introduces up to $m!$ choices, where $m=\log_2 L$; $m!=2^{\Theta(m\log m)}$ is not bounded by $L^{O(1)}=2^{O(m)}$. This does not prove the local algorithm necessary or novel; it shows that the direct “bounded treewidth, therefore FPT synthesis” inference is not a valid derivation.
4. **Why the local frontier is different:** it uses the explicit truth table's residual cofactors and complete-function reachability to merge many candidate partial topologies into states. It is this semantic quotient, with a state bound depending on $e+q$, that supports the claimed $g(s)L^{O(1)}$ bound. The graph parameters alone only restrict each candidate's shape.

The local result should therefore remain stated as an algorithm for complete explicitly represented functions in its exact gate model. It should not be restated as generic treewidth-FPT synthesis, as a result for arbitrary partial truth tables, or as a tree-depth/pathwidth theorem.

## Prior literature: what transfers and what does not

The existing parameterized-structure review contains full theorem statements for Amarilli–Capelli–Monet–Senellart, Razgon–Petke, and Capelli et al. The relevant common limitation is the input/output direction: each takes a specified circuit (or CNF/DNF) and compiles it to a structured representation. For example, Amarilli et al.'s Theorem 4.2 compiles a supplied treewidth-$k$ circuit to d-SDNNF in time $|C|f(k)$ given a decomposition; Capelli et al.'s Theorem 18 compiles a supplied width-$k$ circuit to a TDD in single-exponential width/time in $k$; Razgon–Petke transform a supplied clique-width-$k$ circuit to a bounded-treewidth equivalent circuit, then compile it. They do not establish minimum gate count or search over unknown circuit topologies.

Chakraborty, Foucaud, and Hakanen study graph optimization problems on input graphs of bounded cyclomatic number. Their graph convention confirms $c(G)=|E|-|V|+\kappa(G)$ and that non-tree edges of a spanning tree form a minimum feedback edge set; they derive polynomial-time solvability for their particular distance-based covering problems when cyclomatic number is bounded. This corroborates the graph parameter's meaning and usefulness for fixed input graphs. Those problems' objectives/algorithms do not synthesize Boolean circuits.

The earlier local review of Carmosino–Dang–Jackman (STACS 2026) concerns a different bounded-fanout *simple-extension* problem with a fixed base circuit. Since $e$ implies maximum fan-out ≤e+1, the fan-out hypothesis is numerically bounded on each fixed-e slice, but their theorem also relies on enumerability/number of optimum base circuits and a simple-extension promise. It does not imply an FPT algorithm for arbitrary complete-table MCSP parameterized by $e$; the dependency of the algorithm on the fan-out parameter must also remain FPT rather than appearing in the exponent.

## Status and actionable use

**Correctness classification:** the excess/cyclomatic/fan-out identities and the $\operatorname{tw}\le e+1$ corollary are direct graph derivations under the stated local circuit convention. The local frontier FPT theorem remains a repository proof claim whose correctness evidence/status is recorded in `NOTES_COMPLETE_FRONTIER.md`; this batch did not rebuild, test, or independently reprove its state-completeness argument.

**Publication classification:** the width compilation sources and cyclomatic-number graph source are published proceedings/journal work; their exact metadata and review status are in the sidecar. These sources solve compilation/fixed-graph problems, not local circuit minimization.

**Novelty classification:** no absence-based originality claim. The graph identity is standard cyclomatic-number algebra applied to the circuit incidence multigraph. The complete-table FPT algorithm is a distinct local claim; these structural-parameter results do not subsume it. The wider literature search for equivalent cofactor-frontier algorithms remains open.

Actionable opportunities:

- Formalize the multigraph/output convention and prove the surplus identity directly against the repository's circuit types; confirm treatment of repeated fanins, constants and dead gates.
- Use a spanning-tree-plus-$e$-chords representation as a candidate-topology certificate, but combine it with cofactor-state canonicalization to avoid labeled-tree enumeration.
- Keep pathwidth/tree-depth out of any parameter claim unless a separate bound is proved; test formula-tree examples as negative controls for claimed implications.
- For simple-extension or graph-width algorithms, track the parameter dependence exactly and state that they process a given base/candidate DAG rather than synthesize a global optimum.

## Sources and review status

Machine-readable records are in [circuit-dag-parameter-equivalence-audit.sources.jsonl](circuit-dag-parameter-equivalence-audit.sources.jsonl). Full mathematical sections of the Amarilli et al., Razgon–Petke, Capelli et al., and Chakraborty et al. primary sources were read for the facts cited above. The three Boolean knowledge-compilation source summaries are not repeated here; see the linked parameterized-structure topic for full bibliographic metadata and exact theorem/page notes.
