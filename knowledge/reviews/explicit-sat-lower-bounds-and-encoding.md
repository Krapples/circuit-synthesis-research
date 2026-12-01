# Explicit SAT bounds and encoding measures: comparison audit

**Research scope (2026-12-01):** topic 21 follow-up on explicit SAT-related circuit lower bounds and CNF representation complexity. Full mathematical text reviewed for Emdin et al. (MFCS 2022), Krapivin–Przybocki–Subercaseaux (arXiv 2026), and the two SAT 2026 encoding papers. This is a targeted comparison, not a survey of all proof complexity or cardinality encodings. No solver runs, local builds, or proofs were performed.

## The measures must remain separate

There are at least four different objects in this literature:

1. **Semantic circuit size for a serialized decision language:** a circuit receives the bits of an encoded CNF/SAT instance and outputs whether that instance is satisfiable. This is the measure in the Yianni–Allahyar binary-encoded 3-SAT paper and the local PEqualNP SAT-string results.
2. **CNF encoding complexity of a Boolean function:** minimize clause count in a CNF \(\varphi(X,Y)\) with existential auxiliaries \(Y\), such that \(f(x)=1\iff\exists y\,\varphi(x,y)\). It is nondeterministic, permits arbitrary clause width, and counts clauses. It does not minimize deterministic circuit gates.
3. **Cost of a constraint encoding or reencoding:** minimize clauses/auxiliaries for a fixed relation such as AtMostOne, possibly under propagation-completeness or a prescribed transformation such as BVA. This is a representation/algorithm-class objective, not a general function-circuit lower bound.
4. **Proof length for an UNSAT encoding:** resolution/DRAT/LRAT/etc. proof size is a property of a specific CNF and proof system. It cannot be substituted for clauses, gates, or the circuit-size of the function that decides satisfiability.

A SAT synthesis lower-bound packet needs both a complete semantic correspondence between all target-model circuits of size \(\le s\) and the CNF models, and a checked UNSAT proof of that exact CNF. None of the encoding-size theorems below supplies that local bridge automatically.

## CNF encodings of parity: a direct connection to circuit lower bounds

Gregory Emdin, Alexander S. Kulikov, Ivan Mihajlin, and Nikita Slezkin, “CNF Encodings of Parity,” MFCS 2022, LIPIcs 241, Article 47, pp. 47:1–47:12, DOI [10.4230/LIPIcs.MFCS.2022.47](https://doi.org/10.4230/LIPIcs.MFCS.2022.47). The arXiv full text is v3 (2022-05-16); the proceedings paper is peer-reviewed/published. Reviewed §§1–3, especially Theorem 1, pp. 47:3–47:5 (arXiv HTML §§1.2–2.3), plus the reduction to depth-three circuits.

The encoding definition allows \(s\) guess variables and requires \(f(x)=\bigvee_{y\in\{0,1\}^s}F(x,y)\), where \(F\) is CNF. For parity \(\mathrm{PAR}_n\), Theorem 1 states for every encoding with \(m\) clauses and maximum width \(k\):

- \(m=\Omega(((s+1)/n)2^{n/(s+1)})\);
- \(k\ge n/(s+1)\);
- regardless of \(s\), \(m\ge3n-9\).

The paper gives matching upper bounds up to constants/polylogarithmic losses using a chain of partial parity values. The first tradeoff is derived via the Paturi–Pudlák–Zane Satisfiability Coding Lemma. The authors show how CNF-encoding clause lower bounds imply depth-3 circuit lower bounds; their parameter tradeoff yields a \(2^{\Omega(\sqrt n)}\) depth-3 lower bound for parity. The encoding-to-depth-3 connection is a real bridge, but only into that stated depth-3 model, not into unrestricted fan-in-two DAG size.

**Limit:** parity’s canonical total CNF requires \(2^{n-1}\) clauses (Lemma 2), whereas auxiliary variables change the measure to linear-size clause encoding. The unrestricted-auxiliary bound is only linear. This is a concrete demonstration that truth-table/CNF clauses with existential auxiliaries and B₂ gate count are not interchangeable. Separately, Morizumi’s cited U₂ parity theorem gives size \(3(n-1)\) even with nondeterministic inputs; U₂ excludes XOR and its complement, so this is not a full-B₂ theorem and should not be transferred to other bases.

## General CNF encoding complexity: powerful upper bounds, not circuit-size lower bounds

Andrew Krapivin, Benjamin Przybocki, and Bernardo Subercaseaux, “The CNF Encoding Complexity of Boolean Functions,” arXiv:2611.05614v1, submitted 2026-11-03, DOI 10.48550/arXiv.2611.05614. No peer-reviewed venue was identified in this audit. Full arXiv HTML reviewed for Definition 1; Theorems 2, 4, 5, 6; proof of Theorem 2; Sections 4.1–4.6 and counting arguments (especially §§1.1, 3.1–3.3, 4.2–4.6, 5.2).

Definition 1 sets \(\mathrm{enc}(f)\) to the minimum number of clauses over all existential-auxiliary encodings of \(f\); clause width and auxiliary-variable count are not the objective. Theorem 2: if an ANRAM evaluates \(f\) in time \(t\ge n\), using \(m\) advice bits and reading at most \(b\) advice bits on each input, then \(\mathrm{enc}(f)=\widetilde O(t+\sqrt{mb})\), constructibly in polynomial time given the advice. Its proof guesses only queried advice bits and encodes their consistency with the fixed advice; the multiple-query composition lemma is Theorem 11. This is an encoding upper-bound theorem and a nonuniform Cook–Levin/Robson-style compilation, not a lower bound on circuit synthesis.

Useful quantitative consequences and limitations:

- Theorem 4: every fixed-\(k\) CNF Boolean function on \(n\) variables has an encoding of \(n^k/2^{\Omega_k(\sqrt{\log n})}\) clauses. The efficient polynomial-time Theorem 5 gives \(O_k(n^k(\log\log n)^3/\log^2 n)\). Theorem 4 uses a data structure with superpolynomial preprocessing; Theorem 5 is the explicitly constructible guarantee.
- Their counting lower bound says some \(k\)-CNF functions require \(\Omega_k(n^k/\log n)\) clauses if the **encoding clauses themselves are bounded width**. Since Theorem 4 beats that, unbounded-width clauses are essential in that comparison. This is not a lower bound against unrestricted existential CNF encodings.
- Theorem 6 gives, for support size \(M\le2^{n-1}\), worst-case \(\mathrm{enc}(f)=\Theta(n+\sqrt{M(n-\log M)})\) among Boolean functions with exactly \(M\) satisfying assignments. Corollary: maximum encoding complexity over all n-bit Boolean functions is optimally \(\Theta(2^{n/2})\). These are existential CNF clause bounds, not B₂ gate bounds.
- The applications to Hamiltonian cycle, clique, and independent set depend on exact input representations (binary vs one-hot noted explicitly for Hamiltonian cycle). Do not infer an encoding-independent lower bound for the corresponding decision language from these input-specific upper bounds.

The paper is mathematical prior art for compact SAT reductions and for the distinction between nondeterministic clause representations and fan-in-two deterministic circuits. It does not strengthen local PEqualNP’s semantic circuit bounds, and its `enc(f)` measure does not directly lower-bound the number of clauses in SynSat’s candidate-circuit CNF: the latter encodes a relation between a specification, topology, and candidate assignment rather than a fixed Boolean function by existential projection.

## Cardinality encodings: an unconditional unrestricted encoding lower bound

Andrew Krapivin, Benjamin Przybocki, and Bernardo Subercaseaux, “Near-Optimal Encodings of Cardinality Constraints,” SAT 2026, LIPIcs 377, Article 23, pp. 23:1–23:17, DOI [10.4230/LIPIcs.SAT.2026.23](https://doi.org/10.4230/LIPIcs.SAT.2026.23); full version arXiv:2603.28954. Published proceedings paper; relevant full text §§2–6 reviewed.

For AtMostOne over \(n\) inputs, Theorem 1 gives a propagation-complete encoding with \(2n+2\sqrt{2n}+O(n^{1/3})\) clauses and \(\sqrt{2n}+O(n^{1/3})\) auxiliary variables. Crucially, Theorem 2 proves **every** encoding, without assuming propagation completeness, needs at least \(2n+\sqrt{n+1}-2\) clauses for \(n\ge8\). Therefore the unrestricted encoding optimum is \(2n+\Theta(\sqrt n)\). For AtMost-\(k\), Theorem 3 gives \(4n+O((kn^2)^{1/3})\) clauses and \(O((kn^2)^{1/3})\) auxiliaries; Theorem 4 gives \(2n+O(\sqrt{nk^3\log_k^3 n})\) clauses and the same order auxiliaries. Corollary 10’s lower bound is \(2(n-k)+\Omega(\sqrt{n-k})\), yielding near-tight \(2n+\widetilde\Theta(\sqrt n)\) for polylogarithmic \(k\). The paper also derives a smaller monotone threshold-2 circuit from the encoding (its own circuit consequence, with separate model/cost).

Historical and correction trail: Kučera–Savický–Vorel (TCS 2019) had a near-matching lower bound under propagation completeness; the 2026 Theorem 2 removes that hypothesis. The SAT 2026 paper also identifies a gap in Sinz’s older claimed general linear lower bound for AtMost-\(k\); do not cite that claim as established. The same paper notes counterexamples near \(k=n-O(1)\), where \(O(\log n)\)-clause encodings exist. The theorem is about CNF encodings of a fixed relation with arbitrary auxiliaries, not circuit lower bounds for SAT or synthesis.

## BVA reencoding and why algorithm-class lower bounds are narrower

Benjamin Przybocki, Bernardo Subercaseaux, and Marijn J. H. Heule, “Automated Reencoding Meets Graph Theory,” SAT 2026, LIPIcs 377, Article 29, DOI [10.4230/LIPIcs.SAT.2026.29](https://doi.org/10.4230/LIPIcs.SAT.2026.29); full version arXiv:2603.27774. Published proceedings; §§2–5 and the theorem statements/proofs in §§3–5 reviewed.

Theorem 18 characterizes reencodings achievable by idealized BVA via strict polarized rectifier networks. For arbitrary 2-CNF on \(n\) variables, idealized BVA has sharp worst-case output size \((1+o(1))n^2/\log n\); with the specified simplification prepass, the sharp upper/lower constant becomes \((\log_2 3/4+o(1))n^2/\log n\). For monotone 2-CNF, the sharp bound is \((1/4+o(1))n^2/\log n\), including an information-theoretic lower bound for any output-2-CNF reencoding. For AtMostOne, Theorem 28 says idealized BVA cannot beat \(3n-6\) clauses, despite general encodings using \(2n+o(n)\). This demonstrates a method-specific lower bound: an encoding exists, but BVA’s transformation class cannot produce it.

This is useful for SynSat and exact-synthesis preprocessing only as a model of how to classify a pruning/rewrite: prove reachability/completeness for the chosen transformation class, and do not infer a lower bound for all representations from a heuristic’s inability to find a smaller one. BVA preserves the represented relation through auxiliary-variable reencoding; it is neither a gate-count lower bound nor a solver proof-size bound.

## Exact-SAT kernelization is an adjacent but separate lower bound

Jansen–Pieterse's full-text Exact-SAT result is reviewed in the [second-pass kernelization note](synthesis-encoding-lower-bounds-second-pass.md). For unbounded-clause Exact SAT parameterized by its number (n) of variables, a linear-algebra basis sparsification retains at most (n+1) equations and uses (O(n^2)) bits; unless NP is a subset of coNP/poly, no generalized kernel of (O(n^{2-\epsilon})) bits exists for any fixed ε>0. This bounds polynomial-time instance compression for that exact-one constraint problem. Its output-bit measure, parameter, and solution-preservation question do not imply a lower bound on synthesis-CNF clauses/variables, existential CNF encoding size, semantic Boolean gates, or proof length. Keep it as a nearby encoding result, not a circuit lower bound.

## Comparison with repository research

- **Yianni–Allahyar 2026 binary-encoded 3-SAT:** this is the closest external prior art in semantic circuit size. It proves \((17/7)n-O(n\log\log n/\log n)\) gates over full B₂ for its specific total function \(F_w\) and sparse input-length sequence. Local PEqualNP/SatBridge bounds instead use a self-delimiting bit grammar and their own gate bases/length families. No encoding reduction with controlled bit-length and circuit overhead was identified; the results are currently incomparable. The external paper's weighted gate elimination, robust pair cofactors, degree accounting, and reported Lean proof are direct methods to compare with local recursive elimination, but no theorem transfer follows.
- **Local exact-synthesis CNF:** an UNSAT certificate for one CNF proves a circuit exclusion only after a theorem establishes that the CNF contains every legal circuit topology/model at the tested budget and no spurious satisfying encodings. A clause lower bound for \(\mathrm{enc}(f)\) is not a lower bound on that CNF's clause count, and a proof-size lower bound is a third quantity.
- **Local encoder-cost / common-encoder results:** these concern the specified interface, row functions, auxiliaries and capacity assumptions recorded in `sat-search/NOTES_SAT_ENCODING_BOUNDS.md`. They should not be generalized into lower bounds for arbitrary CNF encodings or semantic circuit size without proving the matching projection/reduction.

## Actionable research opportunities

1. For each proposed SAT/CNF “lower bound,” label the object (serialized language, candidate-synthesis relation, CNF representation, or proof system), cost (gates, clauses, literals, variables, width, proof steps), and quantifier order (all circuits, all encodings, existential auxiliaries, fixed transformation class).
2. Treat the binary-3SAT versus PEqualNP comparison as a reduction question: define a map between valid strings/functions; bound output length and translation circuit size in the exact B₂ or counted-NOT basis. Without this, keep separate theorem entries.
3. Consider using the parity CNF-to-depth-3 bridge as an independent cross-check for any local argument that first produces an existential CNF encoding of a function. The parameter \(s\) (auxiliary count) and clause width must be recorded, and the conclusion stays in the paper’s depth-3 model.
4. Use AtMostOne/AtMost-k exact encoding bounds to benchmark synthesis-CNF encoding overhead, but only after separating auxiliary variables for the input relation from variables naming candidate circuits. Propagation-completeness assumptions affect the achievable upper bound, not the unconditional Theorem 2 floor.
5. For solver preprocessing, model BVA/SBVA and local SynSat rewrites as transformation classes with explicit completeness invariants. An optimum outside the reachable class does not refute the transformation-specific bound; conversely an observed search failure is no lower-bound certificate.
6. Search remains open for a length-controlled equivalence between the local self-delimiting SAT language and the binary 3-SAT family, as well as a proof-system lower bound for the exact local synthesis CNFs. No result in this review closes either.

## Source and review ledger

Persistent identifiers and per-source review/correctness/publication/novelty classifications are in [the JSONL sidecar](explicit-sat-lower-bounds-and-encoding.sources.jsonl). Primary texts: [Emdin et al., MFCS 2022](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2022.47), [Krapivin et al., arXiv 2611.05614](https://arxiv.org/abs/2611.05614), [Krapivin et al., SAT 2026 AtMost encodings](https://doi.org/10.4230/LIPIcs.SAT.2026.23), and [Przybocki et al., SAT 2026 BVA](https://doi.org/10.4230/LIPIcs.SAT.2026.29). The source-level theorem reviews above are not independent proof reconstructions.
