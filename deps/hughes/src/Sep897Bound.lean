import Sep897Base

open Finset
open scoped BigOperators
namespace Sep897
noncomputable section

lemma char_neg (H : ℕ) (x : Mod H) :
    ZMod.stdAddChar (-x) = (starRingEnd ℂ) (ZMod.stdAddChar x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (char_norm H x)]

lemma coeff_neg_norm (H : ℕ) (k : Mod H) : ‖coeff H (-k)‖ = ‖coeff H k‖ := by
  have hc : coeff H (-k) = (starRingEnd ℂ) (coeff H k) := by
    simp [coeff, neg_mul, char_neg, map_mul, map_sum, map_ofNat]
  rw [hc, Complex.norm_conj]

lemma char_mul_nat (H r : ℕ) (k : Mod H) :
    ZMod.stdAddChar (k * (r : Mod H)) = ZMod.stdAddChar k ^ r := by
  rw [mul_comm k, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

lemma char_nat_exp (H k : ℕ) : ZMod.stdAddChar (k : Mod H) =
    Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / (2*H+1)) : ℝ) : ℂ)) := by
  have he := ZMod.stdAddChar_coe (N := 2*H+1) (k : ℤ)
  simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at he
  rw [he]
  congr 1
  push_cast
  ring

lemma denom_lower (H k : ℕ) (hk : k ≤ H) :
    4 * ((k : ℝ) / (2*H+1)) ≤ ‖ZMod.stdAddChar (k : Mod H) - 1‖ := by
  have hm : (0 : ℝ) < 2*H+1 := by positivity
  have h0 : 0 ≤ (k : ℝ) / (2*H+1) := by positivity
  have hhalf : (k : ℝ) / (2*H+1) ≤ 1/2 := by
    rw [div_le_iff₀ hm]
    have hk' : (k : ℝ) ≤ H := by exact_mod_cast hk
    linarith
  have hs := Real.mul_le_sin (x := Real.pi * ((k : ℝ)/(2*H+1)))
    (by positivity) (by nlinarith [Real.pi_pos])
  have hs' : 2 * ((k : ℝ)/(2*H+1)) ≤ Real.sin (Real.pi * ((k : ℝ)/(2*H+1))) := by
    convert hs using 1 <;> field_simp
  rw [char_nat_exp, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  rw [show 2 * Real.pi * ((k : ℝ)/(2*H+1)) / 2 =
    Real.pi * ((k : ℝ)/(2*H+1)) by ring]
  have hab := le_abs_self (Real.sin (Real.pi * ((k : ℝ)/(2*H+1))))
  linarith

lemma coeff_bound (H k : ℕ) (hk0 : 1 ≤ k) (hk : k ≤ H) :
    ‖coeff H (k : Mod H)‖ ≤ 1 / (2 * (k : ℝ)) := by
  have hm : (0 : ℝ) < 2*H+1 := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hd := denom_lower H k hk
  have hdpos : 0 < ‖ZMod.stdAddChar (k : Mod H) - 1‖ :=
    lt_of_lt_of_le (by positivity) hd
  have hne : ZMod.stdAddChar (k : Mod H) ≠ 1 := by
    intro h; simpa [h] using hdpos
  have hnum : ‖ZMod.stdAddChar (k : Mod H) ^ (H+1) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖ZMod.stdAddChar (k : Mod H) ^ (H+1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, char_norm, one_pow, norm_one]; norm_num
  have hnorm : ‖(2 * (H : ℂ)+1)‖ = 2*(H : ℝ)+1 := by
    norm_cast
  rw [coeff, norm_mul, norm_inv, hnorm]
  simp_rw [char_mul_nat]
  rw [geom_sum_eq hne, norm_div]
  calc
    _ ≤ (2*(H : ℝ)+1)⁻¹ * (2 / ‖ZMod.stdAddChar (k : Mod H) - 1‖) := by
      gcongr
    _ ≤ (2*(H : ℝ)+1)⁻¹ * (2 / (4 * ((k : ℝ)/(2*H+1)))) := by
      gcongr
    _ = 1 / (2 * (k : ℝ)) := by field_simp; ring

lemma coeff_zero_bound (H : ℕ) : ‖coeff H 0‖ ≤ 1 := by
  have hm : (0 : ℝ) < 2*H+1 := by positivity
  have hnorm : ‖(2 * (H : ℂ)+1)‖ = 2*(H : ℝ)+1 := by norm_cast
  simp only [coeff, zero_mul, AddChar.map_zero_eq_one, sum_const, card_range,
    nsmul_eq_mul, mul_one, norm_mul, norm_inv, hnorm]
  rw [Complex.norm_natCast]
  rw [← div_eq_inv_mul, div_le_iff₀ hm]
  push_cast
  linarith

end
end Sep897
