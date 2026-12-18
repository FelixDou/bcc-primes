import Mathlib

namespace MainM2

/-- Natural power input, real power output; P = 0 and M = 0 are allowed.
P >= 0 is essential: even natural powers alone do not determine its sign. -/
def Power : Prop :=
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
  ∀ (P : ℝ) (R : ℕ) (M : ℂ),
    0 ≤ P → 1 ≤ R → ‖M‖ ≤ P ^ (2 * R) →
    ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤ P

end MainM2
