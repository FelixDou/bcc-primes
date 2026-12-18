import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def StartFacts : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k →
      3600 * Real.log 4 ≤ Real.log x ∧ 2 ≤ A ∧ 2 ≤ B ∧ 1 ≤ size F k ∧
      v F * size F k ≤ A * B / 2 ∧ BandHyp X ∧
      (∀ i : Fin X.K, 0 ≤ F.c * X.w i) ∧
      (∀ i : Fin X.K, ∀ p ∈ P X i,
        (p : ℝ) ≤ Real.exp (F.c * X.w i) ∧ ¬ (p : ℤ) ∣ F.ν) ∧
      PathBoundAt F.ν k A B (size F k) 1

end RootEdge487
