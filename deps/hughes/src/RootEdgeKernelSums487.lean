import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def KernelSums : Prop :=
  ∀ (k : Kern) (L A0 ηm ψm T0 : ℝ) (ρ : ℝ) (Z : PositionSet ρ) (D a b : ℕ),
    1 ≤ L → 0 < A0 → 1 ≤ k.Y → 1 ≤ D →
    (∀ t, |k.η t| ≤ ηm) → (∀ t, |k.ψ1 t| ≤ ψm) →
    (∀ t, T0 < |t| → k.ψ1 t = 0) → k.cmp = cmpM1 L A0 k.Y →
    ∀ rev : Bool,
      (∑ z ∈ Z.points, ‖modelK k false rev e1 z D a b‖) ≤ 16 * ηm ^ 2 * max ψm 0 ∧
      (∑ z ∈ Z.points, ‖modelK k true rev e1 z D a b‖) ≤
        64 * (2 * max T0 0 + 1) * ηm ^ 2 * max ψm 0 * L ^ (3 * A0)

end RootEdge487
