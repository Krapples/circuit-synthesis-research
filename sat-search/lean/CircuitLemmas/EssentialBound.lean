import CircuitLemmas.Module

namespace CircuitLemmas

/--
For a frontier of wires below `n + t`, the values on the frontier are determined by at most
`|S| + t` primary inputs. Moving the frontier backwards across one binary gate can add at most
two wires while removing the gate output; NOT gates add only their one actual input.
-/
private theorem wires_agree_on_small_support {n m : ℕ} (c : Circuit n m)
    (hw : c.WellFormed) :
    ∀ t ≤ m, ∀ S : Finset ℕ, (∀ w ∈ S, w < n + t) →
      ∃ T : Finset (Fin n), T.card ≤ S.card + t ∧
        ∀ x y : Fin n → Bool, (∀ i ∈ T, x i = y i) →
          ∀ w ∈ S, c.eval x w = c.eval y w := by
  intro t
  induction t with
  | zero =>
      intro _ S hS
      have hbound : ∀ w ∈ S, w < n := by
        intro w hw
        simpa using hS w hw
      let T : Finset (Fin n) := S.attachFin hbound
      have hcard : T.card = S.card := by
        simp [T]
      refine ⟨T, ?_, ?_⟩
      · omega
      · intro x y hxy w hw
        let i : Fin n := ⟨w, hS w hw⟩
        have hi : i ∈ T := by
          simpa [T, i] using hw
        change wval n c.G x (i : ℕ) = wval n c.G y (i : ℕ)
        rw [wval_input n c.G x i, wval_input n c.G y i]
        exact hxy i hi
  | succ t ih =>
      intro htm S hS
      have ht : t < m := by omega
      have htle : t ≤ m := by omega
      let q : ℕ := n + t
      by_cases hq : q ∈ S
      · let g : Gate := c.G t
        have hg : gateWF n t g := by
          simpa [g] using c.gateWF_G hw ht
        let P : Finset ℕ := g.reads
        let S' : Finset ℕ := S.erase q ∪ P
        have hPbound : ∀ w ∈ P, w < n + t := by
          intro w hwP
          change w ∈ g.reads at hwP
          unfold Gate.reads at hwP
          by_cases hop : g.op = Op.not
          · rw [if_pos hop] at hwP
            simp only [Finset.mem_singleton] at hwP
            subst w
            exact hg.1 hop
          · rw [if_neg hop] at hwP
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
            rcases hwP with hleft | hright
            · subst w
              exact (hg.2 hop).1.trans (hg.2 hop).2
            · rcases hright with rfl
              exact (hg.2 hop).2
        have hPcard : P.card ≤ 2 := by
          have hPsub : P ⊆ {g.l, g.r} := by
            intro w hwP
            change w ∈ g.reads at hwP
            unfold Gate.reads at hwP
            by_cases hop : g.op = Op.not
            · rw [if_pos hop] at hwP
              simp only [Finset.mem_singleton] at hwP
              subst w
              simp
            · rw [if_neg hop] at hwP
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
              rcases hwP with hw | hw
              · simp [hw]
              · simp [hw]
          exact (Finset.card_le_card hPsub).trans Finset.card_le_two
        have hS' : ∀ w ∈ S', w < n + t := by
          intro w hw'
          rcases Finset.mem_union.mp hw' with hwErase | hwP
          · rcases Finset.mem_erase.mp hwErase with ⟨hqw, hwS⟩
            have hbound := hS w hwS
            have hne : w ≠ n + t := by simpa [q] using hqw
            omega
          · exact hPbound w hwP
        have hScard : S'.card ≤ S.card + 1 := by
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨q, hq⟩
          calc
            S'.card ≤ (S.erase q).card + P.card := Finset.card_union_le (S.erase q) P
            _ = (S.card - 1) + P.card := by rw [Finset.card_erase_of_mem hq]
            _ ≤ S.card + 1 := by omega
        obtain ⟨T, hT, hAgree⟩ := ih htle S' hS'
        refine ⟨T, ?_, ?_⟩
        · omega
        · intro x y hxy w hwS
          by_cases hwq : w = q
          · subst w
            change wval n c.G x (n + t) = wval n c.G y (n + t)
            rw [wval_gate n c.G x t (c.gateWF_G hw ht),
              wval_gate n c.G y t (c.gateWF_G hw ht)]
            apply Op.eval_congr
            · exact hAgree x y hxy g.l
                (Finset.mem_union_right _ (by
                  change g.l ∈ g.reads
                  unfold Gate.reads
                  split_ifs <;> simp))
            · intro hop
              exact hAgree x y hxy g.r
                (Finset.mem_union_right _ (by
                  change g.r ∈ g.reads
                  unfold Gate.reads
                  rw [if_neg hop]
                  simp))
          · exact hAgree x y hxy w
              (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simpa [q] using hwq, hwS⟩))
      · have hS' : ∀ w ∈ S, w < n + t := by
          intro w hwS
          have hbound := hS w hwS
          have hne : w ≠ n + t := by
            intro hwq
            apply hq
            simpa [q, hwq] using hwS
          omega
        obtain ⟨T, hT, hAgree⟩ := ih htle S hS'
        refine ⟨T, ?_, hAgree⟩
        omega

/-- The number of essential inputs of a computed Boolean function is at most its gate count plus one.

This applies to both the counted-NOT and monotone bases: each gate in the exact model has at most two
actual input wires, and NOT contributes no new input dependence beyond its single operand.
-/
noncomputable def essentialInputs {n : ℕ} (f : (Fin n → Bool) → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => Essential f i

theorem essential_card_le_sizeLE {b : Basis} {n k : ℕ} {f : (Fin n → Bool) → Bool}
    (h : SizeLE b f k) :
    (essentialInputs f).card ≤ k + 1 := by
  classical
  obtain ⟨m, hm, c, hw, _, hc⟩ := h
  obtain ⟨o, ho, hcomputes⟩ := hc
  have hS : ∀ w ∈ ({o} : Finset ℕ), w < n + m := by
    intro w hw
    simp only [Finset.mem_singleton] at hw
    subst w
    exact ho
  obtain ⟨T, hT, hAgree⟩ := wires_agree_on_small_support c hw m (by omega)
    ({o} : Finset ℕ) hS
  let E : Finset (Fin n) := Finset.univ.filter fun i => Essential f i
  have hE : E ⊆ T := by
    intro i hi
    by_contra hnot
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
    have hxy : ∀ j ∈ T, x j = Function.update x i (!x i) j := by
      intro j hj
      have hji : j ≠ i := by
        intro hji
        apply hnot
        simpa [hji] using hj
      rw [Function.update_of_ne hji]
    have hout := hAgree x (Function.update x i (!x i)) hxy o (by simp)
    rw [hcomputes x, hcomputes (Function.update x i (!x i))] at hout
    exact hx hout
  calc
    E.card ≤ T.card := Finset.card_le_card hE
    _ ≤ ({o} : Finset ℕ).card + m := hT
    _ = m + 1 := by simp [Nat.add_comm]
    _ ≤ k + 1 := Nat.add_le_add_right hm 1

end CircuitLemmas
