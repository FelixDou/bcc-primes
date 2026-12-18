import EndBijShared577

namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/- Paper lines 655, 889-947, 1031; extracted from the n43 draft. -/
open Classical in
def Window : Prop :=
  ∀ (n D : ℕ), 1 ≤ D → D < 2 ^ n →
    ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j)⁻¹ *
      ((2 : ℝ) ^ j / D * (if (2 : ℝ) ^ j ≤ D ∧ (D : ℝ) < 2 * 2 ^ j then 1 else 0)) = 1 / D

end EngineEndPlan
