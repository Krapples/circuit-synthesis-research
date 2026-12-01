# Exact synthesis parameterizations: gate threshold versus sharing excess

**Luna follow-up — 2026-12-01.** This is a synthesis of repository source reviews plus an elementary algorithmic comparison; it is not a new exhaustive search or a formal proof. Existing detailed full-text reviews are linked below. The main correction for future novelty statements is that total gate threshold is immediately FPT under explicit complete-table input, while gate excess above the read-once baseline is a materially different parameter.

## Definitions and elementary exact algorithm

Input: the complete truth table of an `n`-input Boolean function, length `L=2^n`; decision threshold `k`; fan-in-two circuits over a fixed finite gate basis, free input wires, arbitrary fan-out, and a single selected output wire. Count binary gates (with unary NOT either included in the threshold as a gate or handled by multiplying the finite per-gate choices by a constant).

A circuit with at most `k` binary gates has at most `k+1` distinct essential input variables in its output cone: unfold the cone into a binary tree; with at most `k` internal binary nodes, there are at most `k+1` leaves, hence no more than `k+1` distinct primary inputs. Therefore an exact decision algorithm first computes the target's essential support. If its size exceeds `k+1`, answer no. Otherwise restrict the table to that support and enumerate every ordered acyclic gate list of length at most `k`. At each gate there are at most `n+k` available sources, a constant number of operations, and the output may be any source. Evaluate each candidate against the explicit table.

The number of descriptions is at most `(k+1)·(c(k+1)^2)^k` after the support test, for a constant `c` depending only on the gate basis. Evaluation costs `O(k·2^{k+1})` per description after support reduction, which can be absorbed into a computable function of `k`; support testing and reading the supplied table cost polynomial time in `L`. Thus this explicit-table decision problem is FPT in the **total gate threshold** `k`: time `f(k)·L^{O(1)}`. This is a direct enumeration argument, not an attribution to a specific paper, and it does not claim practical efficiency.

## Why this does not settle low-excess synthesis

For a trimmed connected circuit with `m` essential inputs, binary-gate count `B`, and read-once baseline `m−1`, the repository's parameter is `e=B−m+1`. Substituting `k=m−1+e` into the preceding total-size algorithm leaves a factor of the form `(m+k)^{O(k)}`. For fixed `e`, this has exponent growing with `m`; it is not bounded by `g(e)L^c` for one constant `c` when `L=2^m`. The elementary FPT proof therefore handles the small-total-size regime, where essential support itself is parameter-bounded; it gives no fixed-excess algorithm as `m` grows.

This distinction also separates three algorithmic settings:

1. **Unknown topology, complete truth table:** enumerate all gate structures or prove a canonical form; the total-gate FPT argument applies to threshold `k`, while local excess requires further structure to avoid an `m`-dependent exponent.
2. **Supplied circuit / fixed order:** OBDD/TDD width and supplied-circuit treewidth algorithms compile a given representation; they do not search all unknown circuit topologies.
3. **Partial specification:** completion can encode hard choices even under compact OBDD representations. Complete-cofactor merging arguments cannot be reused without a proved completion theorem.

## Closest reviewed literature and precise scope

| Source and evidence | Established content | Limit for local synthesis |
|---|---|---|
| Arpe–Manthey, *Approximability of Minimum AND-Circuits*, ECCC TR06-045 Rev. 1 §5, Theorem 16, PDF pp. 14–15; SWAT 2006 and *Algorithmica* 2009. Full ECCC proof reviewed in `excess-fpt-priorart-luna-followup.md`. | Constructive exact FPT/kernelization for AND-only synthesis of a specified list of `k` positive monomials, parameterized by number of requested monomial outputs; variable incidence vectors yield at most `2^k` variable types and a kernel with at most `k2^k` incidences. | `k` counts outputs, not excess or gates. Truth-table on-set-to-DNF conversion changes the optimization problem and does not preserve circuit size/excess. |
| Carmosino–Dang–Jackman, *Simple Circuit Extensions for XOR in PTIME*, STACS 2026, LIPIcs 364, Article 23, §4; primary proceedings HTML and arXiv version reviewed in local follow-up. | Polynomial-time recognition/extension result for the paper's restricted simple extensions of a fixed XOR circuit, under its bounded-fanout/structural hypotheses. | Promise-specific extension of a supplied base, not unrestricted minimum synthesis from a table and not a parameterized bound in `B−m+1`. |
| Sauerhoff–Wegener, *On the complexity of minimizing the OBDD size for incompletely specified functions*, IEEE TCAD 15(11) (1996), pp. 1435–1437, Theorems 1–2; full paper reviewed locally. | NP-completeness and strong inapproximability for completion/minimization of partial OBDDs under a fixed order. | OBDD node count and fixed ordering differ from unrestricted shared fan-in-two gate count; warns that partial care sets are not a harmless input change. |
| Oliveira–Carloni–Villa–Sangiovanni-Vincentelli, *Exact Minimization of Binary Decision Diagrams Using Implicit Techniques*, IEEE TC 47(11) (1998), pp. 1282–1296; author technical report full text reviewed locally. | Binate-cover/implicit-enumeration method for exact fixed-order BDD completion. | Canonical fixed-order representation; no unknown-DAG topology or excess transfer. |
| Lee–Jiang–Mishchenko–Brayton, *Enumeration of Minimum Fanout-Free Circuit Structures*, IWLS 2019, §§2–4, full text reviewed in `low-excess-synthesis-prior-art.md`. | Structural enumeration and verified minimum structures for functions up to five inputs, using fanout-free/formula-oriented structure and an AIG-like basis. | Finite small-arity catalogs and formula length are not an all-arity shared-DAG excess theorem. |
| Reichl–Slivovsky–Szeider, *Circuit Minimization with QBF-Based Exact Synthesis*, AAAI 2023, pp. 4087–4094, full text reviewed in local synthesis records. | QBF-based exact replacement of small multi-output subcircuits, preserving replacement flexibility beyond single-gate don't-care resynthesis. | Local optimization of a supplied circuit, not global minimum topology synthesis or a structural FPT theorem. |

## Implications and novelty classification

- A statement that “exact synthesis is not known FPT” is too broad unless the input model and parameter are given. With complete truth-table input and **total gate threshold**, elementary support reduction and circuit enumeration give an FPT decision algorithm.
- The repository's complete-table distinction-deficit/frontier claim is stronger in a different direction: it seeks FPT in **excess** while the number of essential inputs and the read-once baseline grow. Its current proof/code obligation is still the fixed-polynomial exponent for the subset loops and complete reconstruction; the total-gate enumeration does not discharge it.
- Min-AC and simple-XOR-extension are established adjacent algorithms with different parameters/promises. OBDD/TDD width and treewidth of a supplied candidate circuit concern representations already constrained or supplied. None subsumes the local excess theorem.
- For partial truth tables, the repository's sparse monotone hardness and fixed-order OBDD completion results make the completeness hypothesis central; no general shared-DAG gate-excess completion algorithm was located in the reviewed sources.
- **Correctness:** elementary total-gate FPT argument is directly proved above, conditional only on finite gate basis and explicit table; no Lean formalization claimed. Published neighboring results are source-reviewed at the cited depths.
- **Publication status:** the cited papers are published proceedings/journal articles; the local review records retain version and full-text scope.
- **Potential novelty:** no novelty claim for total-gate FPT (elementary enumeration). Local excess-FPT remains potentially original only as an unresolved question pending complete proof/runtime validation and broader literature review. Finite `e≤3` classification retains its repository grade; external small-arity enumeration does not certify it for arbitrary arity.

## Search boundary

This pass used the existing local primary-source reviews and searched terminology around exact circuit synthesis, parameterized circuit minimization, bounded fan-out, circuit excess, simple extensions, and partial-function completion. It did not perform a fresh comprehensive citation-chain search across all variants; treat unmatched-literature claims as open, not novelty evidence. No new external theorem matching complete-table, unknown-topology single-output synthesis in `g(e)L^c` time was identified in this bounded pass.
