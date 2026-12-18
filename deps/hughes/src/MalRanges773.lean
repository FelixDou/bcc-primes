import ArcL2Plan

namespace MalWork773
open Filter Asymptotics

lemma eventually_ranges (B κ : ℝ) (hB : 0 < B) (hκ : κ < 1) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 1 + Real.log 4 ≤ Real.log x ∧
      Real.log x ^ B < Real.exp (Real.log x ^ (1-κ)) ∧
      2 * x ^ (1/6 : ℝ) ≤ x ^ (1/5 : ℝ) := by
  have hc : 0 < 1-κ := by linarith
  have ho := (isLittleO_log_rpow_atTop hc).const_mul_left B
  have he := ho.def (by norm_num : 0 < (1/2 : ℝ))
  have hl : ∀ᶠ L : ℝ in atTop, L ^ B < Real.exp (L ^ (1-κ)) := by
    filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with L hh hL
    have hLpos : 0 < L := by linarith
    have hpow : 0 < L ^ (1-κ) := Real.rpow_pos_of_pos hLpos _
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB.le hlog),
      abs_of_pos hpow] at hh
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hu : ∀ᶠ x : ℝ in atTop, 2 * x ^ (1/6 : ℝ) ≤ x ^ (1/5 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/30 : ℝ))).eventually
      (eventually_ge_atTop (2 : ℝ))
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with x hh hx
    calc
      2 * x ^ (1/6 : ℝ) ≤ x ^ (1/30 : ℝ) * x ^ (1/6 : ℝ) :=
        mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hx.le _)
      _ = x ^ (1/5 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
  filter_upwards [Real.tendsto_log_atTop.eventually hl, hu,
    eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 + Real.log 4))]
    with x hx1 hx2 hx3 hx4
  exact ⟨hx3, hx4, hx1, hx2⟩

lemma frequency_bound (x t v : ℝ) (hx : 2 ≤ x) (ht : |t| ≤ x ^ (2 : ℝ))
    (hv : |v| ≤ x) : |t+v| ≤ x ^ (3 : ℝ) := by
  norm_num only [Real.rpow_ofNat] at ht ⊢
  have h0 : 0 ≤ x := by linarith
  have hsq : x ≤ x^2 := by nlinarith
  have hcub : x^2+x ≤ x^3 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ x^2) (by linarith : 0 ≤ x-2)]
  exact (abs_add_le t v).trans ((add_le_add ht hv).trans hcub)

lemma harmonic_full (x M : ℝ) (hx : 0 < x) (hlog : 1 + Real.log 4 ≤ Real.log x)
    (hM : 0 < M) (hMx : M ≤ 2*x) :
    ∑ j ∈ Finset.Icc 1 ⌊2*M⌋₊, (1/(j : ℝ)) ≤ 2 * Real.log x := by
  let J : ℕ := ⌊2*M⌋₊
  have hJ : (J : ℝ) ≤ 4*x := (Nat.floor_le (by positivity : 0 ≤ 2*M)).trans (by linarith)
  have hlog0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases hz : J = 0
  · change (∑ j ∈ Finset.Icc 1 J, 1/(j : ℝ)) ≤ _
    simp only [hz, Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1), Finset.sum_empty]
    linarith
  · have hJp : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    calc
      _ = (harmonic J : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div, J]
      _ ≤ 1 + Real.log J := harmonic_le_one_add_log J
      _ ≤ 1 + Real.log (4*x) := add_le_add_right (Real.log_le_log hJp hJ) 1
      _ = 1 + (Real.log 4 + Real.log x) := by rw [Real.log_mul (by norm_num) hx.ne']
      _ ≤ 2 * Real.log x := by linarith

end MalWork773
