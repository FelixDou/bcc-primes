import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def BadBoundary : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (c : ℝ) (G : Finset (Site X)),
    ν ≠ 0 → 1 ≤ k.Y → IsG (setup X) G →
    (∀ i : Fin X.K, 0 ≤ c * X.w i) →
    (∀ i : Fin X.K, ∀ p ∈ P X i, (p : ℝ) ≤ Real.exp (c * X.w i)) →
    ∃ cuts : Finset ℝ, (cuts.card : ℝ) ≤ rootBound X k ν c ∧ BadCuts X k ν G cuts

end RootEdge487
