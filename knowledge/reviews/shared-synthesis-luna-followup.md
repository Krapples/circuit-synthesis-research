# Shared synthesis and decomposition: Luna follow-up

**Worker/grade.** Luna literature pass; source-reviewed and computationally unverified. This is a bounded follow-up to `knowledge/reviews/multioutput-synthesis-second-pass.md`. The requested `knowledge/papers/multi-output-dag-decomposition.md` was not present in the checkout; the available second-pass review was inspected instead. No shared index, bibliography, queue, topic note, or existing file was changed.

## Executive findings

* Classical decomposition is a statement about an interface, not a minimum shared-DAG cost. For a fixed partition, the cofactor/modular-set criterion characterizes whether a component exists; recursive decomposition theory can represent all such partitions, but it does not optimize the implementation cost of component and quotient circuits together.
* The reviewed literature does not provide a theorem saying that an unrestricted multi-output Boolean DAG has an exact synthesis algorithm fixed-parameterized by “circuit excess” (for example, optimum size plus (k)). In fact, unrestricted multi-output minimization is NP-hard for truth-table inputs, even with binary AND/OR and NOT gates.
* Bounded fanout is a real model restriction and can be encoded in exact synthesis, but the source reviewed treats it as a constraint/application rather than proving an excess-FPT theorem. Formula (fanout one) and DAG (shared fanout) counts must not be mixed.
* A recent STACS 2026 result gives an FPT algorithm for a different **simple-extension** problem when the base function's optimal circuits are enumerable, linear-size, and constant-fanout. This is useful structural evidence for a bounded-fanout route, but it is not an FPT algorithm for general exact multi-output synthesis and its parameter is not circuit excess.

## 1. Fixed-partition versus universal decomposition

Jan C. Bioch, “Decomposition of Boolean Functions,” in *Boolean Models and Methods in Mathematics, Computer Science, and Engineering*, Cambridge University Press, 2010, pp. 39–76 (chapter DOI `10.1017/CBO9780511780448.005`; the reviewed preview is the publisher-hosted PDF, pp. 60–76 of the preview).

### Exact statements and assumptions

The chapter treats a Boolean function (f:{0,1}^n\to{0,1}). A simple disjoint decomposition fixes a partition (N=A\mathbin{\dot\cup}B) and asks for (f(x_N)=F(g(x_A),x_B)). In the chapter's Definition 2.1 (PDF p. 63), (A) is a modular set exactly when such a component (g) exists. Lemma 2.1 (PDF p. 65) gives the equivalent Shannon form: (A) is modular iff there are (g) on (A) and (h_0,h_1) on (B) with (f=\bar g h_0\lor g h_1). This is an existence/equivalence theorem for a fixed bound set; it says nothing about the number of AND/OR/NOT gates used to realize (g,h_0,h_1).

For a multi-block (Curtis-style) disjoint decomposition, the chapter defines (f=F[g_i:i\in I]) over a partition of the variables (PDF pp. 62–63). It notes that complex decompositions can be obtained by repeated simple decompositions, but explicitly says generalized multi-output components are outside this chapter's framework and refers to switching-theory literature (PDF p. 60). Thus the source should not be cited as a universal multi-output synthesis theorem.

The chapter's structural results are about all modular sets: Theorem 2.17 is summarized as listing their closure properties (PDF p. 61), and the composition/decomposition tree represents an exponential collection of modular sets in (O(n)) tree size (PDF pp. 60–61). It also reports that recognizing modularity from a DNF is coNP-complete (PDF p. 61), while positive-function special cases admit polynomial-time modular-closure/tree computation (PDF p. 61). These are representation and recognition results, not gate-count optimality results.

### Implication for universal versus fixed partition

For a *fixed* partition, cofactor classes (or the modular-set criterion) can certify the minimum interface width needed by a decomposition. Searching over all partitions is a separate combinatorial problem, and finding a decomposition tree still does not choose minimum-cost implementations of the component and quotient. A sound shared-DAG cost bound therefore needs an explicit construction and gate accounting for both sides, including output polarity, constants, and sharing across multiple outputs. The prior review's warning that `ceil(log₂ r)` is an interface quantity remains correct; this source strengthens it with the exact modular/Shannon equivalence and the all-modular-set perspective.

## 2. General multi-output minimization is hard

Rahul Ilango, Bruno Loff and Igor C. Oliveira, “NP-Hardness of Circuit Minimization for Multi-Output Functions,” *Computational Complexity Conference (CCC 2020)*, LIPIcs 169, Article 22, pp. 22:1–22:36, DOI `10.4230/LIPIcs.CCC.2020.22` (published version and full PDF reviewed).

### Exact model and theorem

The paper fixes circuits with fan-in-two AND and OR gates and NOT gates, and counts every AND, OR and NOT as one gate (published PDF §1.1.1, p. 3; lines 154–157 in the extracted text). A circuit computes (f:{0,1}^n\to{0,1}^m) when each component output function is realized by a gate or input wire. Definition 1 (PDF p. 4) defines Multi-MCSP: (n,m,s) are unary, the total truth table has length (m2^n), and the question is whether a circuit of size at most (s) computes all outputs. The paper proves NP-hardness of this multi-output minimization problem for unrestricted Boolean circuits (main theorem in §4 and abstract); the exact reduction is randomized in its central construction, with the paper's stated probability/error conditions.

The paper also defines Partial-MCSP (Definition 2, PDF p. 4), where only listed input/output pairs must be matched. This matters for local resynthesis: care-set equivalence is a different problem from complete-function equivalence, even though both use shared circuits. The evaluation-function formalism in §4.1.2 (PDF pp. 19–20) makes sharing explicit: one circuit induces all gate functions, and every requested output must be one of those functions.

### Prior-art comparison and consequence

This is a direct hardness barrier for the user's target family: unrestricted shared multi-output gate minimization is not merely a difficult implementation detail. It does not rule out FPT algorithms under a carefully chosen structural parameter, but it gives no basis for assuming that “number of outputs,” interface width, or excess alone yields FPT. Any proposed excess parameter must specify the input representation, basis, whether NOT is charged, whether outputs may be primary inputs, and whether equivalence is total or partial. The result is complementary to Armbruster's restricted APX-hard shared-product model: ILO supplies general Boolean multi-output hardness, while Armbruster supplies a tighter shared-gate objective for a narrow symmetric class.

## 3. Exact synthesis with bounded-fanout constraints

Mathias Soeken, Winston Haaswijk, Eleonora Testa, Alan Mishchenko, Luca G. Amarù, Robert K. Brayton and Giovanni De Micheli, “Practical Exact Synthesis,” DATE 2018 executive-session paper, DOI [10.23919/DATE.2018.8342027](https://doi.org/10.23919/DATE.2018.8342027). The proceedings metadata and abstract were reviewed; the article's full-text link was identified but not reviewed theorem-by-theorem in this bounded pass.

The paper surveys SAT encodings for exact synthesis and explicitly lists fixed-fanout constraints among the constraints supported by exact-synthesis encodings (venue abstract, final paragraph). It discusses multi-level logic, area/depth optimization and constrained synthesis, but does not state a theorem that bounded fanout preserves optimum size, nor an FPT runtime in fanout or excess. In a DAG, a shared node can have fanout greater than one; imposing fanout one turns the object into a formula and may require duplicating subcircuits. Therefore a solver encoding with a fanout cap is a different optimization problem, not a harmless implementation setting. This is an engineering/encoding antecedent, not a structural theorem.

For a bounded-fanout research direction, the safe reusable obligation is: define whether output wires count toward fanout, whether primary-input fanout is bounded, and whether explicit buffers/copies are charged. Then prove a conversion bound before transferring any formula result to DAGs. No such conversion was found in the reviewed exact-synthesis source.

## 4. A bounded-fanout FPT result, but not excess-FPT synthesis

Marco Carmosino, Ngu Dang, and Tim Jackman, “Simple Circuit Extensions for XOR in PTIME,” *43rd International Symposium on Theoretical Aspects of Computer Science (STACS 2026)*, LIPIcs 364, Article 23, pp. 23:1–23:20, DOI [10.4230/LIPIcs.STACS.2026.23](https://doi.org/10.4230/LIPIcs.STACS.2026.23) (published HTML full text reviewed).

### Exact scope

The paper studies the (f)-Simple Extension problem, not general circuit minimization. Its abstract/§4 (HTML lines 7–8 and 316–322) gives an FPT algorithm when optimal circuits for a fixed base function (f) satisfy three conditions: (1) linear size in the truth-table input size, (2) polynomially few optimal circuits up to isomorphism and input permutation, with efficient enumeration, and (3) constant maximum fanout. The algorithm's parameters are the number of optimal-circuit types, maximum fanout, and (CC(f)) (HTML lines 316–319). For XOR, the paper proves the required structural properties: optimal circuits have constant fanout and only (2^{O(n)}) types up to input permutation (HTML lines 314–315), and analyzes binary-tree arrangements of XOR blocks.

### Why it does not answer the target question

The theorem depends on a fixed, highly structured base function and on enumeration of its optimal circuits. It does not optimize an arbitrary (n)-input, (m)-output Boolean function, does not use “optimum plus (k)” as a parameter, and does not imply that all optimal shared DAGs have bounded fanout. It is nevertheless a useful positive template: if a proposed low-excess class yields (i) finitely many normalized optimal cores, (ii) bounded fanout after normalization, and (iii) a bounded number of extension events, an FPT proof might follow by an extension-style enumeration. Those three properties must be proved for the actual basis and output semantics; they cannot be inferred from decomposition width alone.

## Synthesis for the repository

1. Keep three quantities separate in records and code: decomposition interface width (cofactor/modular classes), formula/tree size (fanout one), and shared-DAG gate count (arbitrary fanout). The reviewed sources provide no equality among them.
2. For universal decomposition claims, state the quantifier explicitly: “there exists a partition/component” versus “for every partition” versus “search all partitions and minimize total gate cost.” Bioch supports the first and the structural collection of all modular partitions; it does not support the third.
3. A joint multi-output exact baseline should use the ILO semantics when complete truth tables are intended: every output must be selected from the shared gate pool, and gate accounting must match binary AND/OR plus charged NOT. QBF/SAT encodings may add fanout caps, but that changes the model and requires a separate comparison.
4. The strongest bounded-fanout lead is extension-style structure, not a theorem about circuit excess. Test whether low-excess candidate DAGs admit a bounded number of gate-elimination “stops” and normalized core types; if not, record the obstruction rather than claiming FPT.
5. Literature status after this pass: no authoritative source located that proves fixed-parameter exact synthesis for unrestricted shared multi-output Boolean DAGs parameterized solely by circuit excess. This is an open search result, not a novelty or impossibility claim.

## Source/review status

Full text was available for the Bioch chapter preview, ILO CCC paper, and STACS HTML. The DATE 2018 source was reviewed through the authoritative proceedings abstract/metadata page and linked full-text availability; no independent SAT replay or theorem proof was performed. No builds or tests were run.
