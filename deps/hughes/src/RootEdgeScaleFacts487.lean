import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ScaleFacts : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B →
      1 ≤ Real.log x ∧ ((X.J : ℝ) + 1) ≤ 2 * Real.log x ^ F.κ ∧
      0 ≤ H X F.c ∧ H X F.c ≤ alpha * Real.log x ^ F.θ ∧
      (∀ i : Fin X.K, ((P X i).card : ℝ) / Vb X i ≤ Real.exp (F.c * X.w i)) ∧
      (active X k → 1 / 2 < k.d0 ∧ k.d0 ≤ Real.exp ((X.J : ℝ) * H X F.c) ∧
        1 ≤ size F k ∧ Real.log (size F k) ≤ CT F * Real.log x ^ u F)

end RootEdge487
