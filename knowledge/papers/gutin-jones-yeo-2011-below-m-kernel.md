# Below-universe Hitting Set kernel lower bound

Gregory Gutin, Mark Jones, and Anders Yeo prove that `HitSet(m-k,k)` has no polynomial kernel
unless `coNP ⊆ NP/poly` (Theorem 3). Here `H=(V,F)`, `m=|F|`, the question is whether a hitting
set of size at most `m-k` exists, and `k` is the parameter. The arXiv text states this in its
abstract and proves it in Theorem 3; the result also appeared in *Theoretical Computer Science*
412(41), 5744–5751 (2011).

The Set Cover instance used by the local synthesis barrier is exactly the incidence-matrix dual.
Create one hitting-set vertex for each Set Cover set and one hyperedge for each universe element,
containing the vertices for the sets that cover that element. Then `m` equals the universe size `u`,
and covering the universe with at most `u-k` sets is equivalent to hitting all `m` hyperedges with
at most `m-k` vertices. Removing duplicate incidence rows corresponds to removing duplicate
hyperedges and leaves the available set choices and their budget unchanged.

This source supplies only the conditional kernel lower bound for the below-universe Set Cover
starting problem. The circuit encoding, preprocessing, polynomial parameter transformation, and
bound on the synthesis instance's actual distinction gap are separate local arguments in
[`NOTES_SYNTHESIS_FOLLOWUP.md`](../../sat-search/NOTES_SYNTHESIS_FOLLOWUP.md#a-limit-on-polynomial-preprocessing).

## Source

- [arXiv record](https://arxiv.org/abs/1010.5881), version 3, submitted 2010-10-28.
- [arXiv full text](https://arxiv.org/pdf/1010.5881), Theorem 3, p. 7.
- [Published version](https://doi.org/10.1016/j.tcs.2011.06.018), *Theoretical Computer Science* 412(41), 5744–5751 (2011).

The paper writes the assumption as `coNP ⊆ NP/poly`; the local note uses the equivalent
complementary form `NP ⊆ coNP/poly`. The source theorem does not itself prove the later synthesis
barrier.
