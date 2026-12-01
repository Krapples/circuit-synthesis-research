# Essential-support component bound

## Objective

Use the connected components of a multi-output target's essential-support hypergraph to raise
SynSat's native multi-output gate lower bound, then measure the effect on solver work.

## Bound and proof

For each target `j`, let `S_j` contain every input witnessed essential by two cared assignments that
differ only in that input and require different target values. Let `V = union_j S_j`. Make a
hypergraph with vertex set `V` and one hyperedge `S_j` for each nonempty support. If its connected
components have vertex sets `V_1, ..., V_c`, then every circuit in either native multi-output basis
needs at least

`L_component = sum_i (|V_i| - 1) = |V| - c`

paid gates. Take `max(L_component, incompatibility_clique_bound)`; do not add these lower bounds.

For each witnessed-essential input of an output, changing only that cared input changes the
computed output, so there must be a directed path from the input wire to the chosen output driver.
Ignore wire signs and form the undirected circuit graph with vertices for inputs and gates; constants
may be included as source vertices. Each support-hypergraph component is contained in one weak
circuit component. If such a circuit component has `g` paid gates and `v` essential input vertices,
it has at most `2g` fanin edges and at least `g + v` vertices. Connectedness gives
`2g >= g + v - 1`, so `g >= v - 1`. When it contains `b` support components, this is at least
`sum_i (|V_i| - 1)` over those components. Summing over weak circuit components proves the bound.
The proof allows shared gates: if one weak circuit component contains several support components,
the `b - 1` difference in the connected-graph count covers the shared connection. Unary counted
NOTs use one fanin and are included among paid gate vertices; free complemented wires add no vertex.
Partial targets are covered because each `S_j` uses only dependence witnesses on cared row pairs.

This is a paper proof reviewed by a fresh discovery Sol and an independent fresh review Sol. The
native implementation remains opt-in; the result is not represented as a Lean theorem.

## SynSat integration

`output_lower_bound` reuses its existing cared-row support masks, unions each mask's vertices, and
uses a small disjoint-set structure to count hypergraph components. It takes the maximum of this
bound, the existing per-output support bound, and the existing incompatibility clique. The option
is available through the C++ API and
`synsat_synth_cli --component-support-bound true`; default behavior leaves the new rule off.
`MultiSynthesisResult` and CLI JSON now report the initial lower bound and accumulated SAT conflicts
alongside the existing final bound and SAT-call count.

## Verification and benchmark

The targeted multi-synthesis test exhaustively compares opt-in and baseline decisions/minima for
every pair of two-input partial targets in both native bases. A six-input control with outputs
`x0 AND x1 AND x2` and `x3 AND x4 AND x5` checks that the original bound starts at two and makes two
SAT calls, while the component bound starts at four and directly returns the verified four-gate
construction.

The paired benchmark uses five families (disjoint complete supports, overlapping complete supports,
disjoint partial-care supports, a clique-dominated AND/OR pair, and a single-output control), both
bases, and three repetitions: 30 paired instances per mode. Every run solved in both modes with no
UNKNOWN. Baseline used 42 SAT calls and 8,574 conflicts in 0.617 seconds of aggregate process wall
time. The component bound used 6 SAT calls and 4,221 conflicts in 0.346 seconds. It excluded 36
budget SAT calls overall. Gains came from the disjoint, overlapping and corrected partial-care
families. The clique-dominated and single-output controls showed no bound improvement, as expected.
These are small, six-input regression families and three repetitions; the runtime sample is
exploratory, not a held-out performance claim. Detailed per-run rows are in
[`multi_component_bound_bench.json`](../../results/multi_component_bound_bench.json), with the
reproduction setup in its manifest.

## Reproduction

```powershell
cmake --build sat-search/native/experimental_cdcl/build --config Release --target synsat_test_multi synsat_synth_cli --parallel 8
sat-search/native/experimental_cdcl/build/Release/synsat_test_multi.exe
python -B sat-search/experiments/multi_component_bound_bench.py --repetitions 3 --max-gates 6 --conflict-limit 200000
```

## Next work

Prioritize the measured frontend-encoding gap documented in
[`SYNSAT_NEXT_IMPLEMENTATION_20261129.md`](SYNSAT_NEXT_IMPLEMENTATION_20261129.md). Establish a
Percy-equivalent SynSat control before attributing performance differences to CDCL or adding further
pruning.
