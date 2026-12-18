import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def Envelopes : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k →
      3600 * Real.log 4 ≤ Real.log x ∧ 2 ≤ A ∧ 2 ≤ B ∧ 1 ≤ size F k ∧
      v F * size F k ≤ A * B / 2 ∧ BandHyp X ∧
      (∀ i : Fin X.K, 0 ≤ F.c * X.w i) ∧
      (∀ i : Fin X.K, ∀ p ∈ P X i,
        (p : ℝ) ≤ Real.exp (F.c * X.w i) ∧ ¬ (p : ℤ) ∣ F.ν) ∧
      PathBoundAt F.ν k A B (size F k) 1 ∧
      (∀ p ∈ keys X F.ν (size F k),
        (modulus X p : ℝ) ≤ Real.exp (3 * alpha * Real.log x ^ u F)) ∧
      boundary X k F.ν F.c (size F k) ≤ Real.exp (CB F * Real.log x ^ u F) ∧
      (∀ comp rev : Bool,
        C (setup X) ^ 2 * ∑ p ∈ keys X F.ν (size F k), weight X k comp rev p ≤
          Real.exp (CM F * Real.log x ^ u F))

end RootEdge487
