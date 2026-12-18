import Mathlib
import VsumDefs

/-!
Frozen statements for V2 of Mertens.
All analytic variables and powers below are real. Fin K is zero-based.
VsumPins and the convention pins are conclusions, never hypotheses.
-/
namespace MertensV2

/-- The arithmetic parts (i)--(iii), with the goal's substituted value of f. -/
def V2arith : Prop :=
  Band.VsumPins ∧
  (Real.log (0 : ℝ) = 0 ∧
    (∀ x : ℝ, x / 0 = 0) ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    (∀ x : ℝ, (1 : ℝ) ^ x = 1) ∧
    (∀ L x : ℝ, L < 0 →
      L ^ x = Real.exp (Real.log L * x) * Real.cos (x * Real.pi)) ∧
    (∀ L x : ℝ, 0 < L → L ^ x = Real.exp (Real.log L * x)) ∧
    (∀ x : ℝ, Real.log (Real.exp x) = x)) ∧
  ∀ (K : ℕ), 1 ≤ K → ∀ a : Fin K → ℝ, StrictMono a →
    (∀ i : Fin K, (1 / 10 : ℝ) < a i ∧ a i < (1 / 5 : ℝ)) →
    ∃ L4 : ℝ, ∀ L : ℝ, L4 ≤ L →
      (∀ i : Fin K, Real.log (Real.exp (L ^ (1 / 10 : ℝ))) ≤ L ^ (a i)) ∧
      (∀ i j : Fin K, i < j → 2 * L ^ (a i) < L ^ (a j)) ∧
      (∀ i : Fin K, 2 * L ^ (a i) ≤ L ^ (1 / 5 : ℝ))

/-- The full target (i)--(iv); v0 and L4 precede the universally quantified L. -/
def V2 : Prop :=
  Band.VsumPins ∧
  (Real.log (0 : ℝ) = 0 ∧
    (∀ x : ℝ, x / 0 = 0) ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    (∀ x : ℝ, (1 : ℝ) ^ x = 1) ∧
    (∀ L x : ℝ, L < 0 →
      L ^ x = Real.exp (Real.log L * x) * Real.cos (x * Real.pi)) ∧
    (∀ L x : ℝ, 0 < L → L ^ x = Real.exp (Real.log L * x)) ∧
    (∀ x : ℝ, Real.log (Real.exp x) = x)) ∧
  ∀ (K : ℕ), 1 ≤ K → ∀ a : Fin K → ℝ, StrictMono a →
    (∀ i : Fin K, (1 / 10 : ℝ) < a i ∧ a i < (1 / 5 : ℝ)) →
    ∃ v0 L4 : ℝ, 0 < v0 ∧ ∀ L : ℝ, L4 ≤ L →
      (∀ i : Fin K, Real.log (Real.exp (L ^ (1 / 10 : ℝ))) ≤ L ^ (a i)) ∧
      (∀ i j : Fin K, i < j → 2 * L ^ (a i) < L ^ (a j)) ∧
      (∀ i : Fin K, 2 * L ^ (a i) ≤ L ^ (1 / 5 : ℝ)) ∧
      (∀ i : Fin K, v0 ≤ Band.Vsum 2 (L ^ (a i)))

/-- The exponent hypotheses are satisfiable for each permitted K. -/
def V2NonVac : Prop :=
  Band.VsumPins ∧
  (Real.log (0 : ℝ) = 0 ∧
    (∀ x : ℝ, x / 0 = 0) ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    (∀ x : ℝ, (1 : ℝ) ^ x = 1) ∧
    (∀ L x : ℝ, L < 0 →
      L ^ x = Real.exp (Real.log L * x) * Real.cos (x * Real.pi)) ∧
    (∀ L x : ℝ, 0 < L → L ^ x = Real.exp (Real.log L * x)) ∧
    (∀ x : ℝ, Real.log (Real.exp x) = x)) ∧
  ∀ (K : ℕ), 1 ≤ K → ∃ a : Fin K → ℝ, StrictMono a ∧
    ∀ i : Fin K, (1 / 10 : ℝ) < a i ∧ a i < (1 / 5 : ℝ)

end MertensV2
