# Certificate-intersection matrix as a monotone KW slack matrix

**Luna High follow-up — 2026-12-01.** This is an equivalent-formulation audit for the repository's global minterm/maxterm matrix. It supplements the local regional-port and rank-sharpness audits; it does not re-prove the `rank(H) ≤ 3e−1` claim or certify the guarded construction.

## Exact local statement and model

The repository compares two matrices:

- Global `H[S,T] = |S ∩ T| − 1`, with rows the minimal true certificates (minterms) `S` and columns the minimal zero certificates (maxterms) `T`. For a monotone function, every such pair intersects, so entries are nonnegative integers. The local DAG claim is `rank(H) ≤ 3e−1` for positive binary-gate excess `e = B−m+1` in the trimmed connected monotone AND/OR circuit model. A guarded family claims a selected `GF(2)` minor of rank `3e−1` with `6e+1` essential inputs and `7e` gates; all-`e` construction proof remains open.
- Regional `D[A,B] = 1−|A∩B|`, only on compatible projected certificate pairs with `|A∩B|≤1`. The local claim partitions its 1-cells by port occurrences and obtains `rank_F(D)≤p`. This is a separate matrix and a local port statement, not the global `H` statement.

These definitions and the outstanding local proof obligations are recorded in [the prior-art audit](certificate-sharpness-prior-art-batch.md) and [regional port audit](regional-port-bound-prior-art.md).

## Published equivalent formulation: monotone KW slack / `#∃−1`

Mika Göös, Rahul Jain, and Thomas Watson, “Extension Complexity of Independent Set Polytopes,” first posted as ECCC TR16-070 in 2016 (Revision 1 accepted 10 February 2018), appeared at FOCS 2016, pp. 565–572, DOI [10.1109/FOCS.2016.67](https://doi.org/10.1109/FOCS.2016.67), and in *SIAM Journal on Computing* 47(1), 241–269 (2018), DOI [10.1137/16M109884X](https://doi.org/10.1137/16M109884X). The corrected ECCC full text, especially §§2.1–2.4 and 4.3–4.4, was reviewed. The original FOCS version is an extended abstract; use the ECCC/SIAM version for the detailed statements.

For a monotone Boolean function `f`, the monotone Karchmer–Wigderson game has Alice receive `x∈f⁻¹(1)` and Bob receive `y∈f⁻¹(0)`, and asks them to find a witness `i` with `x_i=1, y_i=0` (ECCC §2.1, p. 3). The paper defines `F=conv(f⁻¹(1))` and an outer polyhedron `F_KW` by the valid inequalities, one for each false input `y`,

`Σ_{i:y_i=0} x_i ≥ 1`.

The slack at true input `x` is therefore

`M(F;F_KW)[x,y] = Σ_{i:y_i=0} x_i − 1 = |{i : x_i=1 and y_i=0}| − 1`.

This is exactly the matrix of the associated “number of witnesses minus one” (`#∃−1`) search game. Its private-coin acceptance probability is proportional to the number of witnesses minus one, and its communication complexity is `log rk_+(M)+Θ(1)` (ECCC §2.1, pp. 3–4). The paper's KW/EF relation gives `log rk_+(M(F;F_KW)) ≤ O(KW⁺(f))` (ECCC §2.2, p. 4), where `KW⁺(f)` is deterministic monotone KW communication complexity and hence monotone circuit depth by the classical KW characterization.

### Exact translation to the local `H`

For a minterm `S`, let `x` be its indicator vector (`x_i=1 iff i∈S`). For a maxterm `T` (the minimal set of variables whose fixing to zero forces `f=0`), let `y` be the maximal false assignment (`y_i=0 iff i∈T`). Then

`Σ_{i:y_i=0} x_i − 1 = |S∩T|−1 = H[S,T]`.

Thus the repository's `H` is not merely analogous to a certificate-intersection matrix: it is the **minterm-row/maxterm-column submatrix** of the canonical monotone-KW slack matrix from this published formulation. Göös–Jain–Watson §2.4 (p. 4) explicitly show that restricting the `#∃−1` matrix to minterms/maxterms changes nonnegative rank by at most an additive `O(n)` (their row decomposition adds a matrix of nonnegative rank at most `n`, and the column argument is symmetric), so the communication measure changes by at most `O(log n)`.

The regional `D` does not equal this slack matrix: `D` is formed after projecting certificates to one read-once region and flips the local overlap convention; the `H` identity counts **all** global witnesses minus one. The region cut, the port rectangle partition, and global excess accounting remain separate repository-specific steps.

## What this does and does not subsume

The source identifies a significant equivalent object for `H`: slack-matrix nonnegative rank and `#∃−1` communication. It supplies a route to **lower-bound** monotone KW depth from nonnegative rank, and an extension-complexity interpretation. It does not state an ordinary-rank upper bound in terms of circuit excess. In particular:

1. `rank(H) ≤ rk_+(H)` is one-way; the known slack/nonnegative-rank characterization does not upper-bound `rank(H)` by `3e−1`.
2. The KW/EF theorem controls `log rk_+` by monotone **depth**, not by `B−m+1`, and it does not give the DAG region decomposition or its `e+r` port budget.
3. The minterm/maxterm restriction observation preserves the nonnegative-rank/communication parameter up to additive `O(n)` / logarithmic communication loss, but it does not transfer an ordinary-rank identity or an excess parameter.
4. The theorem’s graph-polytope application in §4 proves extension-complexity lower bounds for selected independent-set polytopes; it does not imply the local `3e−1` statement or the guarded `6e+1,7e` construction.

The source therefore **does not subsume or contradict** the repository's global rank-vs-excess theorem, regional port rank theorem, or sharpness family. It does correct the literature map: the global certificate matrix already has a standard slack-matrix and witness-count interpretation that can be used to import nonnegative-rank/communication tools, with their exact direction and parameter limits.

## Classifications and next use

- **Mathematical correctness:** source-grounded equivalence by substituting the minterm/maxterm indicator definitions; the paper's communication/factorization statements were full-text reviewed, not independently reproved.
- **Publication status:** peer-reviewed FOCS 2016 and SIAM J. Comput. 47(1) (2018); ECCC TR16-070 Revision 1 is the detailed full version.
- **Novelty:** the `#∃−1`/KW slack formulation is established prior art. The repository's rank-vs-excess theorem and guarded construction remain separate claims; no novelty conclusion follows from this bounded search.
- **Actionable opportunity:** compare exact and fractional/nonnegative ranks of `H` (not only the selected GF(2) minor) and test whether slack/communication certificates can sharpen lower bounds on monotone **depth** or constrain a specific low-excess family. Any such use must prove a conversion back to gate count/excess; the published KW/EF relation alone does not do so.

## Search scope

Queries covered the exact expression `|S∩T|−1`, “number of witnesses minus one”, monotone KW slack matrix, minterm/maxterm nonnegative rank, locally-intersecting rank, intersection matrix, and `rank(H)`/excess. The fresh exact match was Göös–Jain–Watson; Lokam rectangle-rank, Gál–Pudlák local-intersection matrices, KW rectangle-DAG, and Hrubeš epsilon-sensitive positive Hamming-distance matrices remain adjacent but distinct. This was a focused equivalence search, not a comprehensive Google Scholar citation census; non-hits are not novelty evidence.
