import Prefix732
import Primitive732
import Mass732
namespace PrimProbe732
open Finset

lemma sum_trivial (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (y : ℝ) (hy : 0 ≤ y) :
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤ y := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  calc
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
        ∑ n ∈ Icc 1 ⌊y⌋₊, (1:ℝ) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_intCast]
      have hmu : |((ArithmeticFunction.moebius n : ℤ):ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      exact mul_le_one₀ hmu (norm_nonneg _) (χ.norm_le_one _)
    _ = ⌊y⌋₊ := by simp
    _ ≤ y := Nat.floor_le hy

lemma reciprocal_mass (q : ℕ) (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ (q:ℝ)^2 := by
  apply le_trans _ (half_mass q hq s hs)
  apply sum_le_sum
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hs n hn).1
  have hn0 : (0:ℝ) < n := by linarith
  apply (inv_le_inv₀ hn0 (Real.sqrt_pos.mpr hn0)).mpr
  apply (Real.sqrt_le_left hn0.le).mpr
  nlinarith

lemma reciprocal_tail (q : ℕ) (hq : 0 < q) (s : Finset ℕ) (x : ℝ) (hx : 0 < x)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q)
    (hlarge : ∀ n ∈ s, Real.sqrt x < n) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 := by
  calc
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ ∑ n ∈ s, (Real.sqrt (Real.sqrt x))⁻¹ * (Real.sqrt n)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hs n hn).1
      have hs0 := Real.sqrt_pos.mpr hn0
      have he : (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn0.le]
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hs0.le)
      apply (inv_le_inv₀ hs0 (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx))).mpr
      exact Real.sqrt_le_sqrt (hlarge n hn).le
    _ = (Real.sqrt (Real.sqrt x))⁻¹ * ∑ n ∈ s, (Real.sqrt n)⁻¹ := (mul_sum ..).symm
    _ ≤ (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (half_mass q hq s hs) (by positivity)

end PrimProbe732
