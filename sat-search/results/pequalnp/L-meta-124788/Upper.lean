import Mathlib
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

open PEqualNP.CircuitLowerBounds

def zeroNotWitness : Circuit := ⟨
  [ ⟨.or, [0, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [12, 13]⟩,
    ⟨.or, [0, 2]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [15, 16]⟩,
    ⟨.or, [3, 4]⟩, ⟨.or, [0, 18]⟩, ⟨.or, [7, 8]⟩,
    ⟨.and, [19, 20]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [22, 10]⟩,
    ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [24, 25]⟩,
    ⟨.or, [14, 17]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩,
    ⟨.or, [29, 26]⟩ ], 30⟩

def oneNotWitness : Circuit := ⟨
  [ ⟨.or, [1, 5]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 10]⟩,
    ⟨.or, [2, 3]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 8]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [3, 4]⟩,
    ⟨.or, [20, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [21, 22]⟩,
    ⟨.or, [7, 11]⟩, ⟨.and, [12, 24]⟩, ⟨.or, [14, 16]⟩,
    ⟨.or, [26, 19]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩,
    ⟨.not, [29]⟩ ], 30⟩

def oneNotWitness18 : Circuit := ⟨
  [ ⟨.or, [6, 9]⟩, ⟨.and, [1, 12]⟩,
    ⟨.or, [9, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [2, 15]⟩,
    ⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [18, 10]⟩,
    ⟨.and, [17, 19]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩,
    ⟨.and, [21, 22]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 24]⟩,
    ⟨.or, [13, 16]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [26, 27]⟩,
    ⟨.or, [28, 25]⟩ ], 29⟩

theorem zeroNotUpper :
    PEqualNP.MetaComplexity.FanInTwo zeroNotWitness ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 zeroNotWitness ∧
    PEqualNP.NotBracket.notCount zeroNotWitness = 0 ∧
    zeroNotWitness.size ≤ 19 ∧
    PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit (5760582255 : ℕ) (6 * i.val + j.val))
      zeroNotWitness := by
  refine ⟨?_, by decide +kernel, by decide, by decide, by decide +kernel⟩
  intro gate member
  simp only [zeroNotWitness, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem oneNotUpper :
    PEqualNP.MetaComplexity.FanInTwo oneNotWitness ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 oneNotWitness ∧
    PEqualNP.NotBracket.notCount oneNotWitness ≤ 1 ∧
    oneNotWitness.size ≤ 19 ∧
    PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit (5760582255 : ℕ) (6 * i.val + j.val))
      oneNotWitness := by
  refine ⟨?_, by decide +kernel, by decide, by decide, by decide +kernel⟩
  intro gate member
  simp only [oneNotWitness, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

#print axioms zeroNotUpper
#print axioms oneNotUpper

theorem oneNotUpper18 :
    PEqualNP.MetaComplexity.FanInTwo oneNotWitness18 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 oneNotWitness18 ∧
    PEqualNP.NotBracket.notCount oneNotWitness18 ≤ 1 ∧
    oneNotWitness18.size ≤ 18 ∧
    PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit (5760582255 : ℕ) (6 * i.val + j.val))
      oneNotWitness18 := by
  refine ⟨?_, by decide +kernel, by decide, by decide, by decide +kernel⟩
  intro gate member
  simp only [oneNotWitness18, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

#print axioms oneNotUpper18
