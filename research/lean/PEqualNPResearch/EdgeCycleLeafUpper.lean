import Mathlib
import PEqualNP.Defs

namespace PEqualNPResearch

private def edgeCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [0, 9]⟩,
    ⟨.or, [1, 3]⟩, ⟨.and, [2, 11]⟩,
    ⟨.or, [3, 5]⟩, ⟨.and, [4, 13]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [10, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 100000 in
theorem edgeCycleLeaf_upper :
    PEqualNP.MetaComplexity.HasCircuitSize 8
      (fun x : Fin 8 → Bool =>
        (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) || (x 3 && x 4) ||
        (x 4 && x 5) || (x 5 && x 6) || (x 0 && x 6) || (x 0 && x 7)) 11 := by
  refine ⟨edgeCircuit, ?_, by decide, by decide⟩
  unfold PEqualNP.MetaComplexity.FanInTwo
  simp [edgeCircuit]

end PEqualNPResearch
