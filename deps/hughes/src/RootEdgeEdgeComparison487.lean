import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def EdgeComparison : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k → ∀ comp rev : Bool,
      |oneMass X k (Real.log x) F.A0 F.ν A B comp rev -
        A * B / (Real.pi ^ 2 / 6) * modelIntegral X k F.ν A B (size F k) comp rev| ≤
      A * B * x ^ (-(1 / 4000 : ℝ))

end RootEdge487
