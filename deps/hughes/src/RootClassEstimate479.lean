import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ClassEstimate; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ClassEstimate : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (a1 b1 a2 b2 a3 b3 : ℝ) (I1 I2 I3 : Set ℝ),
    2 ≤ A → 2 ≤ B → (∀ p ∈ Sp, p.Prime ∧ ¬ (p : ℤ) ∣ ν) →
    1 ≤ a1 → a1 ≤ b1 → b1 ≤ 16 → 1 ≤ a2 → a2 ≤ b2 → b2 ≤ 2 → 0 ≤ a3 → a3 ≤ b3 → b3 ≤ 1 →
    Set.Ioo a1 b1 ⊆ I1 → I1 ⊆ Set.Icc a1 b1 → Set.Ioo a2 b2 ⊆ I2 → I2 ⊆ Set.Icc a2 b2 →
    Set.Ioo a3 b3 ⊆ I3 → I3 ⊆ Set.Icc a3 b3 → I3 ⊆ Set.Ico 0 1 →
    |(lineCount A B ν Sp lam I1 I2 I3 : ℝ) -
        A * B * (b1 - a1) * (b2 - a2) * (b3 - a3) / (Real.pi ^ 2 / 6) *
          ∏ p ∈ Sp, ((p : ℝ) + 1)⁻¹| ≤
      C0 * A * B * (modulus Sp : ℝ) ^ 4 * (min A B) ^ (-(1 / 100 : ℝ))

end RootDecomp479
