import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ErrorAbsorption : Prop :=
  ∀ F : Fixed, Valid F → ∀ C0 : ℝ, 1 ≤ C0 → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x →
      Real.exp (CM F * Real.log x ^ u F) *
        (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
           Real.exp (-(Real.log x) / 1200) +
         Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600)) ≤
        x ^ (-(1 / 4000 : ℝ))

end RootEdge487
