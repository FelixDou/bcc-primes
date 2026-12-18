import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def GeometryEnvelopes : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k →
      (∀ p ∈ keys X F.ν (size F k),
        (modulus X p : ℝ) ≤ Real.exp (3 * alpha * Real.log x ^ u F)) ∧
      boundary X k F.ν F.c (size F k) ≤ Real.exp (CB F * Real.log x ^ u F)

end RootEdge487
