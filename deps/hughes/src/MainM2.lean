import Mathlib

/-!
Frozen M2 for Main, the paper 640, 674-676, 815-816.
No custom numeric definitions: P, heps, and the concluding bound are inline in
exactly the stage goal's forms. All divisions are total field division;
all powers with real exponent use Real.rpow, and ^ K and ^ (2 * R) are natural
powers. The pins are conclusions, not hypotheses. They include the excluded
R = 0 case, where the zero base root would be 1, not 0.

Cmain and L0 are chosen after all fixed data and before L,f,Y,J,R,M. There is
no added hypothesis L >= 1: the proof may choose L0 >= 1. There is no upper
bound on f. M2NonVac quantifies an arbitrary L0 as well as Lstar, so it works
for whichever threshold the proof of M2 chooses. It asserts every input
hypothesis, including a nonzero M satisfying the actual inline moment bound.
-/

namespace MainM2

/-- M2, including closed convention pins, then (i) heps and (ii) the main bound. -/
def M2 : Prop :=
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
    1 ≤ K → 0 < A0 → 0 < C → 0 < theta → theta < 1 →
    0 < cY → 0 < ctheta → 0 ≤ Cl → 0 ≤ Cd →
    ∃ Cmain L0 : ℝ, ∀ (L f Y : ℝ) (J R : ℕ),
      L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C →
      (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ Y → f ≤ cY * Y →
      Real.log Y ≤ ctheta * L ^ theta →
      (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)) ≤ (K : ℝ) + 1) ∧
      (∀ M : ℂ,
        ‖M‖ ≤ (Cl * (L ^ (-A0) * Real.log (2 * Y) + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
              + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))) ^ (2 * R) →
        ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤ Cmain * (L ^ (theta - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹) + L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))))

/-- Arbitrarily large admissible data with Cl > 0 and a nonzero M; L0 is arbitrary. -/
def M2NonVac : Prop :=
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
    1 ≤ K → 0 < A0 → 0 < C → 0 < theta → theta < 1 →
    0 < cY → 0 < ctheta → 0 < Cl → 0 ≤ Cd →
    ∀ L0 Lstar : ℝ, ∃ (L f Y : ℝ) (J R : ℕ) (M : ℂ),
      Lstar ≤ L ∧ L0 ≤ L ∧ 1 ≤ R ∧ (R : ℝ) ≤ L ^ C ∧
      (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 ∧
      L ^ (4 * C * K + 1) ≤ f ∧ 1 ≤ Y ∧ f ≤ cY * Y ∧
      Real.log Y ≤ ctheta * L ^ theta ∧ M ≠ 0 ∧
      ‖M‖ ≤ (Cl * (L ^ (-A0) * Real.log (2 * Y) + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
              + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))) ^ (2 * R)

end MainM2
