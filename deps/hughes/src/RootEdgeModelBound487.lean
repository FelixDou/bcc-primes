import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ModelBound : Prop :=
  ∀ F : Fixed, Valid F → ∃ Cbad x0 : ℝ, 1 ≤ Cbad ∧ 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B T : ℝ),
      At F x X hX k A B → 1 ≤ T → ∀ comp rev : Bool,
      0 ≤ modelIntegral X k F.ν A B T comp rev ∧
      modelIntegral X k F.ν A B T comp rev ≤
        15 * sumConstant F * Cbad * Real.log x ^ (3 * F.A0) * f F X hX ^ (-(1 / 3 : ℝ))

end RootEdge487
