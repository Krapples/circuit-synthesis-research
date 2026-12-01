import CircuitLemmas.Module

namespace CircuitLemmas

/-- Number of binary gates among the first `t` gate slots of `c`. -/
def binaryGateCount {n m : ℕ} (c : Circuit n m) (t : ℕ) : ℕ :=
  (Finset.range t).sum fun j => if (c.G j).op = Op.not then 0 else 1

/-- Total nonnegative cost of the first `t` gates under a user-supplied gate cost. -/
def weightedGateCost {n m : ℕ} (cost : Gate → ℕ) (c : Circuit n m) (t : ℕ) : ℕ :=
  (Finset.range t).sum fun j => cost (c.G j)

private theorem binaryGateCount_mul_cost_le_weightedGateCost {n m : ℕ}
    (c : Circuit n m) (t costFloor : ℕ) (cost : Gate → ℕ)
    (hcost : ∀ g : Gate, g.op ≠ Op.not → costFloor ≤ cost g) :
    costFloor * binaryGateCount c t ≤ weightedGateCost cost c t := by
  classical
  unfold binaryGateCount weightedGateCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hnot : (c.G j).op = Op.not
  · simp [hnot]
  · simp [hnot]
    exact hcost (c.G j) hnot

/--
For a frontier of wires below `n + t`, the values on the frontier are determined by at most
`|S|` plus the number of binary gates before `t` primary inputs. Moving the frontier backwards
across a binary gate can add at most two wires while removing the gate output; a NOT gate adds
only its one actual input and does not increase the support budget.
-/
private theorem wires_agree_on_small_support {n m : ℕ} (c : Circuit n m)
    (hw : c.WellFormed) :
    ∀ t ≤ m, ∀ S : Finset ℕ, (∀ w ∈ S, w < n + t) →
      ∃ T : Finset (Fin n), T.card ≤ S.card + binaryGateCount c t ∧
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
      · simpa [binaryGateCount] using hcard.le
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
      let g : Gate := c.G t
      have hcount : binaryGateCount c (t + 1) =
          binaryGateCount c t + (if g.op = Op.not then 0 else 1) := by
        simp [binaryGateCount, Finset.sum_range_succ, g]
      by_cases hq : q ∈ S
      ·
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
        have hPtwo : P.card ≤ 2 :=
          (Finset.card_le_card hPsub).trans Finset.card_le_two
        have hS' : ∀ w ∈ S', w < n + t := by
          intro w hw'
          rcases Finset.mem_union.mp hw' with hwErase | hwP
          · rcases Finset.mem_erase.mp hwErase with ⟨hqw, hwS⟩
            have hbound := hS w hwS
            have hne : w ≠ n + t := by simpa [q] using hqw
            omega
          · exact hPbound w hwP
        have hScard : S'.card ≤ S.card + (if g.op = Op.not then 0 else 1) := by
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨q, hq⟩
          have hPcardCond : P.card ≤ if g.op = Op.not then 1 else 2 := by
            by_cases hop : g.op = Op.not
            · simp [P, Gate.reads, hop]
            · simpa [hop] using hPtwo
          calc
            S'.card ≤ (S.erase q).card + P.card := Finset.card_union_le (S.erase q) P
            _ ≤ (S.card - 1) + (if g.op = Op.not then 1 else 2) := by
              rw [Finset.card_erase_of_mem hq]
              exact Nat.add_le_add_left hPcardCond _
            _ ≤ S.card + (if g.op = Op.not then 0 else 1) := by
              by_cases hop : g.op = Op.not
              · simpa [hop] using (show (S.card - 1) + 1 ≤ S.card by omega)
              · simpa [hop] using (show (S.card - 1) + 2 ≤ S.card + 1 by omega)
        obtain ⟨T, hT, hAgree⟩ := ih htle S' hS'
        refine ⟨T, ?_, ?_⟩
        · rw [hcount]
          omega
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
        rw [hcount]
        omega

/-- The number of essential inputs of a computed Boolean function is at most its gate count plus one.

This applies to both the counted-NOT and monotone bases: each gate in the exact model has at most two
actual input wires, and NOT contributes no new input dependence beyond its single operand.
-/
noncomputable def essentialInputs {n : ℕ} (f : (Fin n → Bool) → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => Essential f i

noncomputable def essentialOutputInputs {n r : ℕ}
    (F : (Fin n → Bool) → Fin r → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ i : Fin r, Essential (fun x => F x i) j

/-- A circuit computing `f` needs at least `|Ess(f)| - 1` binary gates. -/
theorem essential_card_le_binaryGateCount {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (c : Circuit n m) (hw : c.WellFormed) (hc : c.Computes f) :
    (essentialInputs f).card ≤ binaryGateCount c m + 1 := by
  classical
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
    _ ≤ ({o} : Finset ℕ).card + binaryGateCount c m := hT
    _ = binaryGateCount c m + 1 := by simp [Nat.add_comm]

/-- The union of inputs essential to `r` outputs costs at least `|EssOutputs| - r` binary gates. -/
theorem essential_outputs_card_le_binaryGateCount {n m r : ℕ}
    {F : (Fin n → Bool) → Fin r → Bool} (c : Circuit n m) (hw : c.WellFormed)
    (outputs : Fin r → ℕ) (hout : ∀ i, outputs i < n + m)
    (hcomputes : ∀ x i, c.eval x (outputs i) = F x i) :
    (essentialOutputInputs F).card ≤ r + binaryGateCount c m := by
  classical
  let O : Finset ℕ := Finset.univ.image outputs
  have hO : ∀ w ∈ O, w < n + m := by
    intro w hwO
    rcases Finset.mem_image.mp hwO with ⟨i, -, hi⟩
    rw [← hi]
    exact hout i
  obtain ⟨T, hT, hAgree⟩ := wires_agree_on_small_support c hw m (by omega) O hO
  let E : Finset (Fin n) := Finset.univ.filter fun j =>
    ∃ i : Fin r, Essential (fun x => F x i) j
  have hE : E ⊆ T := by
    intro j hj
    by_contra hnot
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨x, hx⟩ := hi
    have hxy : ∀ k ∈ T, x k = Function.update x j (!x j) k := by
      intro k hk
      have hkj : k ≠ j := by
        intro hkj
        apply hnot
        simpa [hkj] using hk
      rw [Function.update_of_ne hkj]
    have hout := hAgree x (Function.update x j (!x j)) hxy (outputs i) (by
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [hcomputes x i, hcomputes (Function.update x j (!x j)) i] at hout
    exact hx hout
  have hOcard : O.card ≤ r := by
    change (Finset.univ.image outputs).card ≤ r
    calc
      (Finset.univ.image outputs).card ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_image_le
      _ = r := by simp
  calc
    E.card ≤ T.card := Finset.card_le_card hE
    _ ≤ O.card + binaryGateCount c m := hT
    _ ≤ r + binaryGateCount c m := Nat.add_le_add_right hOcard _

/--
If every binary gate costs at least `costFloor`, a circuit computing `f` has weighted gate cost
at least `costFloor * (|Ess(f)| - 1)`. NOT gates may have any nonnegative cost.
-/
theorem essential_card_weighted_cost_lower_bound {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (c : Circuit n m) (hw : c.WellFormed) (hc : c.Computes f)
    (cost : Gate → ℕ) (costFloor : ℕ)
    (hcost : ∀ g : Gate, g.op ≠ Op.not → costFloor ≤ cost g) :
    costFloor * ((essentialInputs f).card - 1) ≤ weightedGateCost cost c m := by
  have hsupport := essential_card_le_binaryGateCount c hw hc
  have hneeded : (essentialInputs f).card - 1 ≤ binaryGateCount c m := by omega
  calc
    costFloor * ((essentialInputs f).card - 1) ≤ costFloor * binaryGateCount c m :=
      Nat.mul_le_mul_left _ hneeded
    _ ≤ weightedGateCost cost c m :=
      binaryGateCount_mul_cost_le_weightedGateCost c m costFloor cost hcost

/--
For `r` outputs, the union of their essential inputs forces weighted gate cost at least
`costFloor * (|EssOutputs| - r)` whenever every binary gate costs at least `costFloor`.
-/
theorem essential_outputs_weighted_cost_lower_bound {n m r : ℕ}
    {F : (Fin n → Bool) → Fin r → Bool} (c : Circuit n m) (hw : c.WellFormed)
    (outputs : Fin r → ℕ) (hout : ∀ i, outputs i < n + m)
    (hcomputes : ∀ x i, c.eval x (outputs i) = F x i)
    (cost : Gate → ℕ) (costFloor : ℕ)
    (hcost : ∀ g : Gate, g.op ≠ Op.not → costFloor ≤ cost g) :
    costFloor * ((essentialOutputInputs F).card - r) ≤ weightedGateCost cost c m := by
  have hsupport := essential_outputs_card_le_binaryGateCount c hw outputs hout hcomputes
  have hneeded : (essentialOutputInputs F).card - r ≤ binaryGateCount c m := by omega
  calc
    costFloor * ((essentialOutputInputs F).card - r) ≤ costFloor * binaryGateCount c m :=
      Nat.mul_le_mul_left _ hneeded
    _ ≤ weightedGateCost cost c m :=
      binaryGateCount_mul_cost_le_weightedGateCost c m costFloor cost hcost

theorem essential_card_le_sizeLE {b : Basis} {n k : ℕ} {f : (Fin n → Bool) → Bool}
    (h : SizeLE b f k) :
    (essentialInputs f).card ≤ k + 1 := by
  classical
  obtain ⟨m, hm, c, hw, _, hc⟩ := h
  have hbinary := essential_card_le_binaryGateCount c hw hc
  have hcount : binaryGateCount c m ≤ m := by
    unfold binaryGateCount
    calc
      (Finset.range m).sum (fun j => if (c.G j).op = Op.not then 0 else 1) ≤
          (Finset.range m).sum (fun _ => 1) := by
        apply Finset.sum_le_sum
        intro j hj
        split_ifs <;> omega
      _ = m := by simp
  calc
    (essentialInputs f).card ≤ binaryGateCount c m + 1 := hbinary
    _ ≤ m + 1 := Nat.add_le_add_right hcount 1
    _ ≤ k + 1 := Nat.add_le_add_right hm 1

end CircuitLemmas
