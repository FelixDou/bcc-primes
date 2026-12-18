import Mathlib

namespace MainM2

/-- Part (i), with the explicit threshold H^4, H = (K:real)^K.
Only the hypotheses needed for heps are retained. The threshold is chosen
from K alone; it is not a new assumption on the root theorem's data. -/
def Eps : Prop :=
  ((∀ x : ℝ, x / 0 = 0) ∧ (0 : ℝ)⁻¹ = 0 ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    Real.log (0 : ℝ) = 0 ∧ Real.sqrt (0 : ℝ) = 0 ∧
    Real.sqrt (-1 : ℝ) = 0 ∧
    (∀ J K : ℕ, 0 < ((J : ℝ) + 1) ^ K) ∧
    (∀ R : ℕ, 1 ≤ R → 0 < (1 : ℝ) / (2 * R) ∧
      (0 : ℝ) ^ ((1 : ℝ) / (2 * R)) = 0 ∧ (0 : ℝ) ^ (2 * R) = 0) ∧
    (1 : ℝ) / (2 * (0 : ℕ)) = 0 ∧
    ((0 : ℝ) ^ ((1 : ℝ) / (2 * (0 : ℕ)))) = 1 ∧
    (∀ (x : ℝ) (n : ℕ), x ^ (n : ℝ) = x ^ n) ∧
    (0.1 : ℝ) = 1 / 10 ∧ (0.05 : ℝ) = 1 / 20 ∧
    ((1 / 2 : ℝ) ^ (2 : ℝ)) = 1 / 4 ∧
    ((1 / 2 : ℝ) ^ (-1 : ℝ)) = 2) ∧
  ∀ (K : ℕ) (C : ℝ), 1 ≤ K → 0 < C →
    ∀ (L f : ℝ) (J R : ℕ),
      1 ≤ L → ((K : ℝ) ^ K) ^ 4 ≤ L →
      (R : ℝ) ≤ L ^ C → (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f →
      ((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)) ≤ (K : ℝ) + 1

end MainM2
