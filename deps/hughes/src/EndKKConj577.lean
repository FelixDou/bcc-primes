import EndBijShared577

namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/- Paper lines 655, 889-947, 1031; extracted from the n43 draft. -/
open Classical in
def KKConj : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B),
    (starRingEnd ℂ) (KK X k L A0 ν A B x y) = KK X k L A0 ν A B x y

end EngineEndPlan
