import EndBijShared577

namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/- Paper lines 655, 889-947, 1031; extracted from the n43 draft. -/
open Classical in
def Weights : Prop :=
  ∀ X : Data, C (setup X) ^ 2 * edgeC X = ∏ i : Fin X.K, (Vb X i ^ (X.J + 2))⁻¹ * (X.J.factorial : ℝ)

end EngineEndPlan
