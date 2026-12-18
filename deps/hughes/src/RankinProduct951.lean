import ReduceDraft951

noncomputable section
open Finset Real
namespace ReduceProbe951

/-- Local comparison; its denominator gap prevents the shifted singularity. -/
theorem shifted_factor (a t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : a * exp t ≤ 3 / 4) :
    (1 - a * exp t)⁻¹ ≤ (1 - a)⁻¹ * exp (8 * a * t) := by
  have hden : 0 < 1 - a * exp t := by linarith
  have hbase : 0 < 1 - a := by linarith
  have hexp : exp t - 1 ≤ 2 * t := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_le (x := t) (by simpa [abs_of_nonneg ht] using ht'))).2
    simpa [abs_of_nonneg ht] using h
  have hexp0 : 1 ≤ exp t := Real.one_le_exp_iff.mpr ht
  have hdiff : 0 ≤ a * exp t - a := by nlinarith
  have hloc : (1 - a) / (1 - a * exp t) ≤ 1 + 4 * (a * exp t - a) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hlinear : 1 + 4 * (a * exp t - a) ≤ 1 + 8 * a * t := by
    have := mul_le_mul_of_nonneg_left hexp ha
    nlinarith
  have hratio : (1 - a) / (1 - a * exp t) ≤ exp (8 * a * t) :=
    hloc.trans (hlinear.trans (by simpa [add_comm] using Real.add_one_le_exp (8 * a * t)))
  apply (inv_le_iff_one_le_mul₀ hden).mpr
  have := (div_le_iff₀ hden).mp hratio
  have hid : (1 - a) * ((1 - a)⁻¹ * exp (8 * a * t) * (1 - a * exp t)) =
      exp (8 * a * t) * (1 - a * exp t) := by
    field_simp
  nlinarith

/-- Uniform gap, including the smallest prime 2. -/
theorem prime_shift_gap (p δ : ℝ) (hp : 2 ≤ p) (hδ : δ ≤ 1 / 4) :
    p ^ (-1 + δ) ≤ 3 / 4 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hu0 : 0 ≤ p ^ (-1 + δ) := Real.rpow_nonneg hp0.le _
  have hsquare : (p ^ (-1 + δ)) ^ 2 = p ^ ((-1 + δ) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  have hpow : p ^ ((-1 + δ) * 2) ≤ p ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hinv : p⁻¹ ≤ 1 / 2 := by simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp)
  rw [Real.rpow_neg_one] at hpow
  nlinarith

theorem prime_factor_comparison (p δ : ℝ) (hp : 2 ≤ p) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 4) (ht : δ * log p ≤ 1) :
    (1 - p ^ (-1 + δ))⁻¹ ≤
      (1 - p⁻¹)⁻¹ * exp (8 * δ * (log p / p)) := by
  have hp0 : 0 < p := by linarith
  have hrepr : p ^ (-1 + δ) = p⁻¹ * exp (δ * log p) := by
    rw [Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    rw [mul_comm (log p) δ]
  have h := shifted_factor p⁻¹ (δ * log p) (inv_nonneg.mpr hp0.le)
    (by simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp))
    (mul_nonneg hδ (log_nonneg (by linarith))) ht
    (by rw [← hrepr]; exact prime_shift_gap p δ hp hδ')
  rw [← hrepr] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-- The only analytic cost of shifting the finite Euler product is the first Mertens sum. -/
theorem shifted_comparison (Z : ℝ) (hZ : Real.exp 4 ≤ Z) :
    shiftedProduct Z ≤ ordinaryProduct Z *
      exp (8 / log Z * MertensV3.primeLogSum Z) := by
  have he4 : (2 : ℝ) ≤ exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hz : 2 ≤ Z := he4.trans hZ
  have hl : 4 ≤ log Z := by
    have := Real.log_le_log (Real.exp_pos 4) hZ
    simpa using this
  have hl0 : 0 < log Z := by linarith
  have hδ : 0 ≤ 1 / log Z := by positivity
  have hδ' : 1 / log Z ≤ 1 / 4 := by
    exact one_div_le_one_div_of_le (by norm_num) hl
  have hp (p : ℕ) (hm : p ∈ Nat.primesLE ⌊Z⌋₊) : 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Z := by
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hm
    exact ⟨by exact_mod_cast hp.two_le, (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))⟩
  have hc (p : ℕ) (hm : p ∈ Nat.primesLE ⌊Z⌋₊) :=
    prime_factor_comparison p (1 / log Z) (hp p hm).1 hδ hδ' (by
      have hlog := Real.log_le_log (by linarith [(hp p hm).1]) (hp p hm).2
      exact (div_le_one hl0).2 hlog |> (by simpa [div_eq_mul_inv, mul_comm] using ·))
  unfold shiftedProduct ordinaryProduct
  calc
    _ ≤ ∏ p ∈ Nat.primesLE ⌊Z⌋₊,
        ((1 - (p : ℝ)⁻¹)⁻¹ * exp (8 * (1 / log Z) * (log p / p))) := by
      exact Finset.prod_le_prod₀ (fun p hm => inv_nonneg.mpr (by
        have := prime_shift_gap p (1 / log Z) (hp p hm).1 hδ'
        linarith)) hc
    _ = (∏ p ∈ Nat.primesLE ⌊Z⌋₊, (1 - (p : ℝ)⁻¹)⁻¹) *
        exp (8 / log Z * MertensV3.primeLogSum Z) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      unfold MertensV3.primeLogSum
      rw [← Finset.mul_sum]
      congr 1
      ring

/-- This is conditional on the ordinary-product bound, which is a separate draft node. -/
theorem shifted_upper_of (hfirst : MertensV3.First) (hordinary : OrdinaryProductUpper) :
    ShiftedProductUpper := by
  obtain ⟨D, hD, hfirst⟩ := hfirst.2
  obtain ⟨C, hC, hord⟩ := hordinary
  refine ⟨C * exp (8 * (1 + D)), mul_pos hC (exp_pos _), fun Z hZ => ?_⟩
  have hl : 4 ≤ log Z := by
    simpa using Real.log_le_log (Real.exp_pos 4) hZ
  have hz : 2 ≤ Z := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hlog0 : 0 < log Z := by linarith
  have hsum : MertensV3.primeLogSum Z ≤ log Z + D := by
    have := (abs_le.mp (hfirst Z hz)).2
    linarith
  have hexp : 8 / log Z * MertensV3.primeLogSum Z ≤ 8 * (1 + D) := by
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8 / log Z)
    have hD' : D / log Z ≤ D := (div_le_self hD (by linarith))
    have heq : 8 / log Z * (log Z + D) = 8 * (1 + D / log Z) := by field_simp
    rw [heq] at hmul
    linarith
  calc
    shiftedProduct Z ≤ ordinaryProduct Z * exp (8 / log Z * MertensV3.primeLogSum Z) :=
      shifted_comparison Z hZ
    _ ≤ (C * log Z) * exp (8 * (1 + D)) :=
      mul_le_mul (hord Z hz) (Real.exp_le_exp.mpr hexp) (exp_nonneg _) (by positivity)
    _ = C * exp (8 * (1 + D)) * log Z := by ring

end ReduceProbe951
