# L-meta-524 target-specific CEGAR prototype

`search_524.py` is preserved from its original location, `.scratch-sat/search_524.py`.
The source was moved without editing. Its SHA-256 before and after the move is
`C86B32A2867D8544EE4EAE1AAE0D70872AEE1E196B74D5542D2017A02CB5ADC5`.

## Target and scope

The script searches exactly sized AND/OR/NOT circuits for the 8-variable edge function
`f(x) = OR_e [ (x & e) == e ]`, using edge masks
`3, 6, 12, 24, 48, 96, 65, 129`. It seeds SAT with selected rows, checks candidate circuits
against all 256 inputs, then adds counterexample rows and repeats (CEGAR).

## Evidence limitation

The script prints a witness circuit or a bare `UNSAT` result and solver statistics. It does not
emit or check a proof certificate, so an `UNSAT` result from this prototype is computational
evidence only. It is historical research code, not a maintained solver entry point.

## Original Lean proof source

`L_meta_524_upper_original.lean` preserves the former tracked file `.scratch-sat/L_meta_524_upper.lean` byte-for-byte. Its SHA-256 is `051874CDDED1CBD00C1E5B2CE5DDB0614075BA2704A882DD642DC2C8F8C12DDB`; its last source commit is `25fb68c69678b2a39a61f7cd7d486ca8165e6d81` (2026-11-24).

The source states the 8-input edge-cycle-plus-leaf circuit upper bound `edgeCycleLeaf_upper`. Under Lean `leanprover/lean4:v4.36.0`, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and PEqualNP revision `d9f1ea2300fb989bcc5a183cc7a06e2dfaad0859`, the original proof script failed at line 27: its `change` tactic reported that the pattern was “not definitionally equal to target”. This records a proof-script compatibility failure, not a refutation of the theorem.

The same proposition is checked in the maintained `research/lean/PEqualNPResearch/EdgeCycleLeafUpper.lean` module under the explicit namespace `PEqualNPResearch`. Its proof uses kernel reduction (`decide`) with no added hypotheses. Rebuild and audit it from the repository root with:

```powershell
Push-Location research/lean
lake build PEqualNPResearch
lake env lean PEqualNPResearchAxioms.lean
Pop-Location
```

The axiom report is limited to `propext`, `Classical.choice`, and `Quot.sound`.