# Exact-synthesis encoding adequacy: normal-form and certificate boundary

**Luna third pass, 2026-12-01.** I compared the existing proof-certificate reviews and topic note with one additional primary source that exposes both an exact truth-table SAT encoding and a QBF variant. This is a focused source review, not a survey of the already covered DRAT/LRAT/FRAT/VeriPB/PBLean systems.

## Primary source

Franz-Xaver Reichl, *Improving Synthesis of Skolem Functions and Boolean Circuits*, doctoral dissertation, Technische Universität Wien, dated 2024-11-28; repository record and DOI registered 2025, DOI [10.34726/hss.2025.127724](https://doi.org/10.34726/hss.2025.127724), persistent repository handle [20.500.12708/222106](https://repositum.tuwien.at/handle/20.500.12708/222106). The thesis is in English and published as a dissertation; no journal/conference version of this thesis was verified. Full text was reviewed for Part II §§8.1.3, 9.1–9.3 (printed pp. 67, 75–83), with particular attention to Lemma 9.1 and Corollary 9.1 (p. 76), the SAT encoding (pp. 77–81), and QBF encoding (pp. 82–83). The thesis itself describes the SAT encoding as a recap from prior work, chiefly Haaswijk et al.; the encoding is not claimed here as a new result.

## Exact model and encoding facts

The thesis defines a circuit as a labeled DAG with ordered primary inputs/outputs; circuit size is gate count (§8.1.3, p. 67). For fixed fan-in (k), each gate is labeled by an arbitrary Boolean function on (k) inputs. Its “normal” Boolean functions satisfy (f(0^n)=0^m); f_norm is defined by XORing every output with the constant vector (f(0^n)) (p. 67). The encoding uses a topological ordering, so a gate can select only primary inputs or earlier gates.

The SAT encoding for an ℓ-gate circuit uses (i) selection variables for each gate's fan-ins, (ii) a truth-table bit for each gate and each input row, (iii) function-table variables for each gate's local (k)-ary operation, and (iv) output-selection variables. Exactly-(k) fan-in constraints, exactly-one output-source constraints, gate compatibility for each local input tuple and truth-table row, and output correctness constraints make a satisfying assignment decode to a circuit computing the specified truth table (Chapter 9.2, pp. 77–81). The thesis recommends sequential counters for cardinality conditions when (k>2), citing Sinz (2005); those auxiliary-variable clauses need their own encoding-adequacy lemma in a formal proof.

The alternate QBF encoding quantifies circuit choices existentially, input rows universally, and gate values existentially:

`exists S,F,O; forall I; exists G. Corr AND output-cardinality AND (fanin-cardinality AND compatibility for every gate)`

(compatibility constraint Eq. 9.1 and the QBF formula in §9.3, pp. 82–83). The universal input assignment captures the complete-function condition without enumerating a separate row variable for every input; the final existential gate values must be constrained by compatibility. This is a QBF specification, not an LRAT proof object, and does not become a SAT certificate just because it encodes synthesis.

## Size-preserving normal-form lemma and transfer limit

Lemma 9.1 proves that, if (C) computes a normal function (f), the polarity-normalized network C_norm computes the same (f); the construction keeps one corresponding gate per original gate, so C_norm has equal size (p. 76). Corollary 9.1 concludes that a minimum-size circuit for a normal function has a same-size normal circuit. This justifies restricting the exact-synthesis gate-function domain for that target class, under the thesis's fixed-fanin arbitrary-function gate-count model.

The hypothesis is material. For a non-normal target (f), first normalizing the output gives f_norm, and restoring output polarity can require extra output gates; the thesis explicitly notes an added gate for outputs that are negated input projections in its multi-output discussion (pp. 76–77). Thus this lemma alone does not prove size-preserving completeness for every target under a model that charges NOT gates, has free signed wires, fixes allowed constants, or uses a different output convention. Each such transfer needs an explicit gate/polarity accounting argument. This is a concrete place to avoid silently importing a normal-function reduction into PEqualNP's target families.

## What this means for a checked exclusion

There are two different adequacy obligations:

1. **Exact synthesis CNF:** every legal ℓ-gate circuit in the pinned model must yield a satisfying assignment of the exact CNF; and every satisfying assignment must decode to a legal circuit computing the target. Both directions are needed for a faithful SAT-based exact-synthesis decision or optimum. The normal-form lemma can discharge a restriction only when its hypotheses and size preservation match the target/model.
2. **Counterexample miter CNF:** for a fixed candidate circuit, it is sufficient for a semantic exclusion that every counterexample input to the circuit/specification induces a satisfying assignment of the miter CNF. A checked refutation then proves equivalence. The reverse implication is useful for faithfully encoding counterexamples but is not needed for the UNSAT-to-equivalence direction.

For either construction, DRAT/LRAT/GRAT/PB checking proves a statement about the exact parsed formula and checker semantics; it does not prove that the generator emitted the intended circuit constraints. Add a formal correspondence lemma connecting the local generator's actual variables/clauses (including cardinality auxiliaries, symmetry restrictions and any preprocessing) to the pinned circuit model before assigning a circuit-lower-bound grade. For an optimum claim, pair the exclusions below the claimed bound with a checked witness at the bound. The QBF alternative requires a QBF proof/certificate path and the same model bridge.

## Classifications and applicability

**Mathematical correctness:** Lemma 9.1, Corollary 9.1 and the encoding definitions were read in the dissertation; no independent reconstruction or mechanized proof check was performed. **Publication status:** doctoral dissertation in the TU Wien repository, not a peer-reviewed journal/conference paper in this record. **Potential novelty:** no novelty claim. The value is a source-grounded adequacy checklist and a precise normal-target size-preservation condition, not a new theorem for SynSat. It complements the repository's existing certificate-system records rather than duplicating their checker audits.

Practical next step: formalize one small local synthesis CNF generator against a parameterized ordered-DAG circuit semantics. Prove both circuit-to-assignment and assignment-to-circuit directions for the unrestricted local model; prove a separate representative-preservation theorem for each symmetry restriction; then replay one LRAT certificate against the derived formula. Start with a direct counterexample-miter instance if a smaller first theorem is needed.
