# Bibliography duplicate-record migration audit

**Date:** 2026-12-01. **Action:** merged 15 duplicate bibliographic rows representing identical works that had acquired duplicate registry rows during independent research batches. All old IDs and former persistent keys remain aliases; review, correctness, publication and novelty records, source URLs, DOIs, arXiv IDs, and version histories were unioned. The source-level sidecars and individual topic reviews were retained unchanged.

## Canonical record map

| Canonical ID | Preserved former ID alias |
|---|---|
| `haaswijk2020-exact-synthesis` | `haaswijk-soeken-mishchenko-demicheli-tcad-2020` |
| `ilango-focs-2020-constant-depth-formula-partial-mcsp` | `ilango2020-partial-mcsp` |
| `ilango-loff-oliveira-ccc-2020-multifunction-circuit-minimization` | `ilango-loff-oliveira2020-multimcsp` |
| `pitt-valiant-jacm-1988-computational-limitations-learning-examples` | `pitt-valiant1988-learning-examples` |
| `hastad-1998-demorgan-formula-shrinkage` | `hastad-1998-shrinkage-exponent` |
| `schnorr-1974-zwei-lineare-untere-schranken` | `schnorr-1974-parity-bound` |
| `atserias-fichte-thurley-2011` | `atserias-fichte-thurley-2011-clause-learning` |
| `kojevnikov-kulikov-yaroslavtsev-2009-sat` | `doi:10.1007/978-3-642-02777-2_5` |
| `kardes-2026-nearly-optimal-negation-bounds` | `kardes-2026-eccc-negation-monotone` |
| `mishra-santhanam-2026-general-b2-lower-bound` | `eccc:TR26-260-rev1` |
| `wesonga-2026-formalizing-parity-circuit-lower-bounds` | `wesonga-2026-parity-lean` |
| `jukna-2025-boolean-readk-multilinear` | `doi:10.1016/j.dam.2024.09.023` |
| `pipatsrisawat-darwiche-2011` | `pipatsrisawat-darwiche-2011-cdcl-resolution` |
| `cavalar-lu-2023-comparator-circuits-shrinkage` | `cavalar-lu-2023-comparator-shrinkage` |
| `de-rezende-vinyals-2025-colourful-sunflowers` | `derezende-vinyals-2025-lifting-colourful-sunflowers` |

## Distinct lineage exception

`amarilli-monet-senellart-2018-icdt-width-structure` and `amarilli-capelli-monet-senellart-2020-kc-width` remain separate records. The 2018 ICDT paper has three authors and a distinct title; the 2020 journal paper has four authors and is an expanded/reworked article. The journal entry carries the conference DOI as version lineage, which is not evidence of duplicate identity.

No theorem statements or source files were removed. The merge affects only the bibliography registry's one-record-per-work view; historical identifiers continue resolving through aliases.
