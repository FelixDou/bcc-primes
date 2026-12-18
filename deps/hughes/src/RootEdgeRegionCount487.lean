import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def RegionCount : Prop :=
  ∃ C0 : ℝ, 1 ≤ C0 ∧
    ∀ (X : Data) (k : Kern) (ν : ℤ) (c L A B T : ℝ) (p : Key X),
      ν ≠ 0 → 2 ≤ A → 2 ≤ B → 1 ≤ T → 3600 * Real.log 4 ≤ L →
      Real.exp (L / 6) ≤ A → Real.exp (L / 6) ≤ B →
      |(ν : ℝ)| * T ≤ A * B / 2 → BandHyp X →
      (∀ i : Fin X.K, 0 ≤ c * X.w i) →
      (∀ i : Fin X.K, ∀ q ∈ P X i, (q : ℝ) ≤ Real.exp (c * X.w i) ∧ ¬ (q : ℤ) ∣ ν) →
      1 ≤ k.Y → p ∈ keys X ν T →
      |(count X k ν A B p : ℝ) -
        A * B / (Real.pi ^ 2 / 6) * density X p * (volume (region X k ν A B p)).toReal| ≤
      A * B * (64 * C0 * (modulus X p : ℝ) ^ 4 * Real.exp (-L / 1200) +
        boundary X k ν c T * Real.exp (-L / 3600))

end RootEdge487
