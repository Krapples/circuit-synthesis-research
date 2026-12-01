"""Generate the shared family AND(x₀,x₁), …, AND(x₀,…,xₙ₋₁) without truth tables."""

import argparse
import json
from pathlib import Path


LEAN = """import Lean

namespace CircuitStructure

abbrev Gate := Nat × Option Nat

def fanins (gate : Gate) : List Nat := gate.1 :: gate.2.toList

def binaryCount (gates : List Gate) : Nat :=
  (gates.filter fun gate => gate.2.isSome).length

theorem read_count (gates : List Gate) :
    (gates.flatMap fanins).length = gates.length + binaryCount gates := by
  induction gates with
  | nil => rfl
  | cons gate rest ih =>
    obtain ⟨left, right⟩ := gate
    cases right <;> simp [fanins, binaryCount, ih] <;> omega

-- Number the live inputs and gate outputs consecutively. Every live wire
-- feeds a retained gate or is selected by at least one external output.
theorem live_wire_bound (inputs : Nat) (gates : List Gate) (outputs : List Nat)
    (covered : List.range (inputs + gates.length) ⊆ gates.flatMap fanins ++ outputs.eraseDups) :
    inputs ≤ binaryCount gates + outputs.eraseDups.length := by
  have counts := List.nodup_range.length_le_of_subset covered
  simp only [List.length_range, List.length_append, read_count] at counts
  omega

end CircuitStructure

namespace PrefixAnd

abbrev Input := Nat → Bool
abbrev Signal := Input → Prop

def conjunction (k : Nat) (x : Input) : Prop :=
  ∀ i, i < k → x i = true

theorem step (k : Nat) (x : Input) :
    conjunction (k + 1) x ↔ conjunction k x ∧ x k = true := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  · intro ⟨h, hk⟩ i hi
    by_cases e : i = k
    · simpa [e] using hk
    · exact h i (by omega)

-- The chain starts at input 0. Each later stage uses the previous wire
-- and one additional input, so stage k costs exactly k binary gates.
def chain (x : Input) : Nat → Prop
  | 0 => x 0 = true
  | k + 1 => chain x k ∧ x (k + 1) = true

theorem chain_correct (x : Input) (k : Nat) :
    chain x k ↔ conjunction (k + 1) x := by
  induction k with
  | zero =>
    constructor
    · intro h i hi
      have atZero : i = 0 := by omega
      simpa [atZero, chain] using h
    · intro h
      exact h 0 (by omega)
  | succ k ih =>
    simp only [chain]
    exact (and_congr_left fun _ => ih).trans (step (k + 1) x).symm

theorem threshold (k m : Nat) :
    conjunction k (fun i => decide (i < m)) ↔ k ≤ m := by
  constructor
  · intro h
    by_cases hle : k ≤ m
    · exact hle
    · have hm := h m (by omega)
      simp at hm
  · intro h i hi
    exact decide_eq_true (by omega)

theorem prefix_injective : Function.Injective conjunction := by
  intro a b hab
  have ab : a ≤ b := (threshold a b).mp (hab.symm ▸ (threshold b b).mpr (by omega))
  have ba : b ≤ a := (threshold b a).mp (hab ▸ (threshold a a).mpr (by omega))
  omega

def zeroInput : Input := fun _ => false

def normalize (f : Signal) (x : Input) : Prop := ¬ (f x ↔ f zeroInput)

theorem normalize_complement (f : Signal) :
    normalize (fun x => ¬ f x) = normalize f := by
  funext x
  apply propext
  by_cases h : f x <;> by_cases hz : f zeroInput <;> simp [normalize, h, hz]

theorem normalize_prefix (k : Nat) (hk : 0 < k) :
    normalize (conjunction k) = conjunction k := by
  have hz : ¬ conjunction k zeroInput := by
    intro h
    have h0 := h 0 hk
    simp [zeroInput] at h0
  funext x
  apply propext
  simp [normalize, hz]

def outputs (count : Nat) : List Signal :=
  (List.range count).map (fun i => conjunction (i + 2))

theorem gate_capacity (count : Nat) (gateSignals : List Signal)
    (covered : outputs count ⊆ gateSignals.map normalize) :
    count ≤ gateSignals.length := by
  have distinct : (outputs count).Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun h e => h (by have := prefix_injective e; omega))
  simpa [outputs] using distinct.length_le_of_subset covered

def primary (axis : Nat) : Signal := fun x => x axis = true

theorem prefix_ne_primary (k axis : Nat) (hk : 2 ≤ k) :
    conjunction k ≠ primary axis := by
  intro equality
  let single : Input := fun i => decide (i = axis)
  have agrees : conjunction k single := (congrFun equality single).mpr (by simp [single, primary])
  let other := if axis = 0 then 1 else 0
  have hlt : other < k := by
    dsimp [other]
    split <;> omega
  have hne : other ≠ axis := by
    dsimp [other]
    split <;> omega
  have impossible := agrees other hlt
  simp [single, hne] at impossible

theorem gate_capacity_from_wires (count inputs : Nat) (gateSignals : List Signal)
    (covered : outputs count ⊆
      gateSignals.map normalize ++ ((fun _ => False) :: (List.range inputs).map primary)) :
    count ≤ gateSignals.length := by
  apply gate_capacity count gateSignals
  intro target ht
  have wire := covered ht
  rw [List.mem_append] at wire
  rcases wire with gate | base
  · exact gate
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_cons] at base
    rcases base with constant | projection
    · have impossible := (congrFun constant (fun _ => true)).mp (by intro j hj; rfl)
      exact impossible.elim
    · obtain ⟨axis, _, equality⟩ := List.mem_map.mp projection
      exact (prefix_ne_primary (i + 2) axis (by omega) equality.symm).elim

def separate : Nat → Nat
  | 0 => 0
  | count + 1 => separate count + (count + 1)

theorem sharing_identity (count : Nat) :
    2 * separate count = (count + 1) * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [separate, Nat.mul_add, ih, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

-- For any requested factor, the certified independent cost outgrows
-- the shared linear cost at that factor once count + 1 is large enough.
theorem sharing_factor (count factor : Nat) (large : 2 * factor ≤ count + 1) :
    factor * count ≤ separate count := by
  have scaled := Nat.mul_le_mul_right count large
  rw [Nat.mul_assoc, ← sharing_identity count] at scaled
  omega

end PrefixAnd
"""


def prefix_witness(inputs):
    """Return the chain in the native wire convention with one output per gate."""
    if inputs < 2:
        raise ValueError("a prefix family needs at least two inputs")
    gates = [(2, 3)]
    for axis in range(2, inputs):
        gates.append((inputs + axis, axis + 2))
    return {
        "n": inputs,
        "gates": gates,
        "outputs": list(range(inputs + 2, 2 * inputs + 1)),
        "joint_gates": inputs - 1,
        "separate_gate_sum": inputs * (inputs - 1) // 2,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--inputs", type=int, help="emit the symbolic chain as JSON")
    action.add_argument("--lean", type=Path, help="write the input-count-parametric Lean lemmas")
    args = parser.parse_args()
    if args.lean:
        args.lean.write_text(LEAN, encoding="utf-8", newline="\n")
    elif args.inputs < 2:
        parser.error("--inputs must be at least 2")
    else:
        print(json.dumps(prefix_witness(args.inputs)))


if __name__ == "__main__":
    main()
