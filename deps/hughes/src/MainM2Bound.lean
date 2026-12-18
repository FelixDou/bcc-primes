import Mathlib

namespace MainM2

/-- Part (ii) before extracting a root. No custom abbreviations are used.
This stronger piece needs only A0,C,theta >= 0, f,L,Y >= 1; it needs neither
R >= 1, the packing bound, the stronger lower bound on f, nor theta < 1.
The coefficient is fully explicit and depends only on fixed data. -/
def Bound : Prop :=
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
  ∀ (K : ℕ) (A0 C theta cY ctheta Cl Cd : ℝ),
    0 ≤ A0 → 0 ≤ C → 0 ≤ theta → 0 < cY → 0 ≤ ctheta →
    0 ≤ Cl → 0 ≤ Cd →
    ∀ (L f Y : ℝ) (J R : ℕ),
      1 ≤ L → 1 ≤ f → 1 ≤ Y → (R : ℝ) ≤ L ^ C →
      f ≤ cY * Y → Real.log Y ≤ ctheta * L ^ theta →
      0 ≤ (Cl * (L ^ (-A0) * Real.log (2 * Y) + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
              + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))) ∧
      (Cl * (L ^ (-A0) * Real.log (2 * Y) + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
              + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))) ≤
        (Cl * (Real.log 2 + ctheta + 40 * cY ^ (1 / 20 : ℝ) + 2)
          + Cd * (Real.sqrt (K : ℝ) + Real.sqrt ((K : ℝ) ^ K)
              + (K : ℝ) ^ K * (1 + cY ^ (1 / 20 : ℝ)))) *
        (L ^ (theta - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹) + L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)))

end MainM2
