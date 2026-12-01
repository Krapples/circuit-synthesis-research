# Monotone circuit lower bounds: approximation, sunflower refinements, and scope

**Review date:** 2026-12-01. **Status:** targeted full-text review of Alon–Boppana (1987),
Cavalar–Kumar–Rossman (2020 conference / 2022 journal), Błasiok–Meierhöfer (CCC 2025), and
Cavalar et al. (ECCC Rev. 1, 2025; STOC 2026). At the time of this pass, de Rezende–Vinyals
(CCC 2025) and Pich (arXiv 2022) were abstract/metadata-only; later full-text reviews are linked below. Source IDs and review scope are recorded in the adjacent
`.sources.jsonl`. This pass supplements, rather than replaces, the selected-source account in
[`../papers/foundations.md`](../papers/foundations.md) and the read-k model audit.

## Models and strongest results

All circuit size results below concern shared DAG circuits over binary monotone AND/OR gates,
unless explicitly stated. Monotone means no NOT gates. A monotone lower bound does not transfer
to a basis with negation. For graph functions, distinguish the graph's number of vertices from
the number of Boolean input bits (typically quadratic in the vertex count).

### Clique: from Razborov to Alon–Boppana

Razborov's 1985 approximation method gives (n^{\Omega(k)}) monotone circuit size for
\(\mathrm{CLIQUE}_{k,n}\) in the range (k\leq \log n\), where inputs are the
\({n\choose2}\) possible graph edges. The argument inductively replaces a small circuit's
gate functions by simple monotone DNFs on positive and negative test distributions. In the
clique setting, DNF terms are edge sets; a large family of bounded-size terms has a sunflower,
and replacing its petals by the core incurs bounded error on the selected negative distribution.
The accumulated gatewise approximation error forces a circuit lower bound. Razborov's
“On the Method of Approximations,” STOC 1989, provides the general exposition.

Alon and Boppana's published 1987 paper sharpens the clique bound. Their Theorem/result on
pp. 2–3 gives, for \(s=\lfloor(m/(8\log m))^{2/3}\rfloor\),
\[
 L^+(\mathrm{CLIQUE}(m,s))=\exp(\Omega((m/\log m)^{1/3})),
\]
where \(m\) is the number of graph vertices and \(L^+\) is monotone circuit size. For fixed
\(s\), the paper also proves \(\Omega(m^s/(\log m)^s)\) AND gates. A strengthened
approximation statement makes even a coarse maximum-clique gap require superpolynomial monotone
size. These are monotone AND/OR results; the graph input length is \({m\choose2}\). The proof
organizes the lower bound as a distance from the target function to an appropriate lattice of
approximators, then chooses a lattice whose distance is large.

### Robust sunflowers strengthen the explicit-function and clique bounds

Cavalar, Kumar and Rossman first reported the robust-sunflower method at LATIN 2020; the expanded
journal version, *Algorithmica* 84 (2022), reviews the method and proves improved theorems. The
key replacement is a \((p,\epsilon)\)-robust sunflower: for a p-random subset \(W\), with
probability at least \(1-\epsilon\), some member of the family lies inside \(W\cup Y\), where
\(Y\) is the common core. Their source states a robust-sunflower bound and combines it with
improved sunflower theorems to get \(2^{\Omega(\sqrt n/\log n)}\) monotone circuit size for
an explicit n-variable Harnik–Raz function (journal §2; equivalent to
\(2^{n^{1/2-o(1)}}\)). For clique, a clique-sunflower variant proves
\(n^{\Omega(k)}\) monotone circuit size for \(\mathrm{CLIQUE}_{k,n}\) when
\(k\leq n^{1/3-o(1)}\) (journal §3), improving Alon–Boppana's parameter range at small k,
but its optimized exact-clique exponent remains \(2^{\widetilde\Omega(n^{1/3})}\).
Their truly exponential \(\exp(\Omega(n))\) theorem is for **monotone real arithmetic
circuits** computing specified multilinear polynomials, not Boolean circuits; keep this model
separate (journal §4).

### Clique approximation: 2025 theorem improves the clique exponent

Błasiok and Meierhöfer, CCC 2025, DOI 10.4230/LIPIcs.CCC.2025.4 (full proceedings text,
Theorem 3 and Corollary 5 reviewed), combine the Cavalar–Kumar–Rossman clique-sunflower idea
with improved sunflower bounds. In their distributional problem, the negative input is
\(G(n,p)\) for \(p=n^{-2/(\alpha-1)}\), and the positive input is a uniformly random isolated
\(\beta\)-clique; the circuit must distinguish these distributions. Theorem 3 states that if
\(\alpha\beta<n^{1-\delta}/\log n\), any monotone circuit solving the distributional problem
has size at least \(n^{\Omega(\delta^2\alpha)}\). Corollary 5 yields
\(n^{\Omega(\delta^2 k)}\) for clique when
\(k\leq n^{1/2-\delta}/\log^2 n\), and an optimized
\(2^{\widetilde\Omega(\sqrt n)}\) lower bound where n is graph vertices. Since the adjacency
matrix has \(\Theta(n^2)\) bits, this is \(2^{\Omega(m^{1/4})}\) in input-bit parameter m.
The paper also gives a matching-scale upper bound for the approximation promise: Theorem 4
constructs a monotone circuit of size \(O(n^{\delta^2\alpha/2})\) when
\(\beta\geq n^{1-\delta}\). The source's comparison section notes independent contemporaneous
work of de Rezende–Vinyals using query-to-communication lifting for the clique-vs-colorable
promise; that is a different proof route, not an approximation-method improvement.

### Perfect matching: a new matching-sunflower lemma

Cavalar, Göös, Riazanov, Sofronova and Sokolov, “Monotone Circuit Complexity of Matching,”
ECCC TR25-102 Rev. 1 (2025-11-06) and STOC 2026, pp. 1128–1132, DOI
10.1145/3798129.3800824, prove for the bipartite perfect-matching function
\(\mathrm{MATCH}:\{0,1\}^{n^2}\to\{0,1\}\):
\[
\mathrm{MATCH}\text{ requires monotone circuit size }2^{n^{1/3-o(1)}}.
\]
Here n is each side's vertex count; the adjacency matrix has n² input bits. The proof uses the
odd-cut distribution on nonmatching graphs and a new matching-sunflower lemma. For a family
\(\mathcal M\) of \(\ell\)-matchings, the stated lemma says that size at least
\((c\ell\log^2(\ell/\epsilon))^\ell\) forces an \(\epsilon\)-matching sunflower. The
authors reduce this to robust sunflowers and plug it into the usual gate-by-gate DNF
approximation. Their quantitative proof gives
\(\log^3 S\,\log^2 n\geq\Omega(n)\) for circuit size S, equivalent to the displayed
subexponential-in-n exponent. It improves Razborov's earlier quasipolynomial
\(n^{\Omega(\log n)}\) monotone lower bound for bipartite matching, while general Boolean
circuits for matching are polynomial size. The paper extends the argument to odd factor and
padded low-depth functions; those results have different target classes and should be recorded
separately if used.

## Method invariant and limitations

The transferable proof architecture is: choose positive/negative distributions; replace each
gate's function by a bounded-complexity monotone DNF approximator; maintain a per-gate error
budget; compress large term families using a (robust) sunflower whose core changes the negative
distribution only slightly; and show the resulting simple DNF cannot correlate with the target.
For matching, replace ordinary set sunflowers with families of partial matchings and an odd-cut
negative distribution. For clique, robust clique-sunflowers allow finer control of graph-edge
probabilities. These are global distributional approximation arguments, not rank decompositions.

The 2022 robust-sunflower paper explicitly says its approximation/sunflower framework should not
be expected to exceed \(2^{n^{1/2-o(1)}}\) for its explicit function (§2.8). Its 2022-era
claim that the best explicit monotone Boolean circuit lower bound was
\(2^{n^{1/2-o(1)}}\) is superseded for CLIQUE by the CCC 2025 work. The explicit Harnik–Raz
function remains stronger in terms of input bits than the 2025 clique bound. No reviewed result
establishes \(2^{\Omega(n)}\) monotone circuit size for an explicit n-variable monotone
Boolean function; arithmetic-circuit exponential lower bounds do not answer that Boolean
question. Further, monotone lower bounds say nothing directly about circuits with NOTs, so
they cannot strengthen PEqualNP's counted-NOT or unrestricted-basis claims without a model-
preserving reduction.

## Comparison with repository certificate-intersection rank

The local port theorem is for complete monotone Boolean functions and partitions certificate
pairs into rectangles induced by each port occurrence; its local matrix is
\(D[A,B]=1-|A\cap B|\) on compatible projected minterms and zero certificates. Its rank is
bounded by the number of port rectangles. In contrast, approximation proofs manipulate a
monotone DNF/set-family representation and bound statistical error under selected distributions.
The sunflower “core” is a set intersection, but it is not a certificate-intersection matrix or
rank factorization. We found no theorem that derives the local D partition, rank ≤ ports, or
global \(e=B-m+1\) aggregation from the approximation-method papers.

Actionable transfer is methodological only: an exact small circuit can be studied via minterm
families and canonical simplification, but any attempted bridge must preserve the local
certificate-pair partition property and give a rank inequality independently of distributional
error. Conversely, the rank theorem may be viewed as a finite exact invariant that complements
approximation arguments; the local sharpness construction should continue to be proved on its
own guard conditions. Keep ordinary sunflower, robust sunflower, matching sunflower and local
certificate-port partition as four distinct combinatorial objects.

## Search trail and status

Queries used theorem language for monotone CLIQUE, Razborov approximation method, robust
sunflowers, clique-sunflowers, bipartite perfect matching, matchings, and localizability; trails
followed Razborov → Alon–Boppana → Cavalar–Kumar–Rossman and current robust-sunflower works.
Full mathematical text was inspected for Alon–Boppana, Cavalar–Kumar–Rossman, Błasiok–Meierhöfer,
and Cavalar et al. The original 1985 Russian publication and Razborov 1989 STOC exposition were
not directly reviewed here; their roles are attributed from primary later papers and bibliographic
records. A subsequent Luna review now covers Pich’s complete 30-page arXiv v1, Definitions 1–6 and
Theorems 2–5; see [`Pich localizability full-text review`](pich-localizability-fulltext-luna-followup.md).
The separate de Rezende–Vinyals rectangle-DAG review also supersedes its former abstract-only label.
No independent proof reconstruction was performed.
