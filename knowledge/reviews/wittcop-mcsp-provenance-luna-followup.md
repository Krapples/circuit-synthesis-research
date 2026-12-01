# Provenance follow-up: hosted MCSP lower-bound manuscript

**Luna bounded source audit, 2026-12-01.** This follow-up concerns identity, version, publication and formal-artifact provenance only. It does not re-audit the mathematical argument; see [the critical mathematical audit](wittcop-mcsp-critical-mathematical-audit.md) and [the initial source audit](wittcop-mcsp-manuscript-source-audit.md).

## Finding

The only located copy remains the 13-page [Academia.edu upload](https://www.academia.edu/180415409/2N_Circuit_Lower_Bounds_for_the_Minimum_Circuit_Size_Problem), which labels the author “J. A. Wittcop,” dates the manuscript November 2026, and includes a “Version 2” note in the manuscript text. The page indexes a full text and says a PDF is available. The manuscript’s Section 11 lists Lean declaration names, states that Mathlib was used, and says a proof archive is attached; the text also lists which auxiliary estimates are not formalized. I found no separately downloadable Lean project, repository URL, archive identifier, commit, or public build instructions in the indexed page/text.

Exact-title, author-name, theorem-fragment, and platform-restricted web searches for arXiv, ECCC, DBLP, proceedings, Lean, and GitHub returned the Academia page but no independently verifiable author-controlled source or scholarly record. Search results also show several other November 2026 mathematics/theory uploads attributed to the same initials and surname on Academia. That pattern is not independent identity verification: no institutional affiliation, author homepage, ORCID, email, or cross-linked scholarly profile was established in this check.

## Status classification

- **Mathematical correctness:** remains open / independently unverified; provenance findings do not change the prior critical audit.
- **Publication status:** hosted manuscript upload; no refereed venue, DOI, arXiv identifier, ECCC report, or proceedings entry located in this bounded search.
- **Formal verification status:** source-reported Lean 4/Mathlib formalization; exact project, theorem statement, dependency closure, axioms, and reproducible build remain unavailable to this review. A list of Lean declaration names is not itself a machine-checkable artifact.
- **Novelty:** unresolved. Platform/index non-hits do not establish originality, and the page itself describes its “newness” claim as literature-search dependent.

## Search trail and limits

Searches run 2026-12-01:

1. `"2N Circuit Lower Bounds for the Minimum Circuit Size Problem" Wittcop`
2. `"J. A. Wittcop" mathematics`; `"J. A. Wittcop" Academia`
3. `"MCSP[n−1]" "Wittcop"`; `"(9n-3)N" MCSP circuit lower bounds`
4. Domain-restricted title searches on `dblp.org`, `arxiv.org`, and `eccc.weizmann.ac.il`.
5. `"2N Circuit Lower Bounds" "Lean 4"`; `"d1a" "Wittcop" Lean`; `"J A Wittcop"`.

Search-engine coverage is incomplete, especially for Google Scholar indexing, private/unindexed repositories, and newly posted records. No conclusion about nonexistence or novelty follows. The next useful provenance check is a direct author-controlled Lean archive/repository or an independently indexed publication record; absent that, keep the theorem classified as an important but unverified hosted claim.

## Sources

- Academia.edu host page and indexed full text: [2N Circuit Lower Bounds for the Minimum Circuit Size Problem](https://www.academia.edu/180415409/2N_Circuit_Lower_Bounds_for_the_Minimum_Circuit_Size_Problem), particularly manuscript front matter and Section 11 (PDF pp. 1, 11–12); full indexed text inspected, but no attached Lean source archive was independently obtained.
- Search-result query trails are recorded in the adjacent `.sources.jsonl` sidecar. No primary scholarly source beyond the hosted upload was located in this bounded provenance check.
