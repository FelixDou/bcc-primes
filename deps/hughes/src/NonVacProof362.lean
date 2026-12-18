import MainM2

open Filter
namespace M2Proof362

theorem nonvac : MainM2.M2NonVac := by
  constructor
  · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp,
      by norm_num, ?_, ?_, by norm_num, by norm_num,
      Real.rpow_natCast, by norm_num, by norm_num, by norm_num,
      by norm_num [Real.rpow_neg_one]⟩
    · intro x hx
      exact Real.zero_rpow hx
    · intro J K
      positivity
    · intro R hR
      have hRp : 0 < R := by omega
      have he : 0 < (1 : ℝ) / (2 * R) := by positivity
      exact ⟨he, Real.zero_rpow (ne_of_gt he), zero_pow (by omega)⟩
  · intro K A0 C theta cY ctheta Cl Cd hK hA0 hC ht ht1 hcY hct hCl hCd L0 Lstar
    let a : ℝ := 4 * C * K + 1
    let D : ℝ := max 1 cY⁻¹
    have ha : 0 < a := by dsimp [a]; positivity
    have hD1 : 1 ≤ D := le_max_left _ _
    have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
    have hDc : 1 ≤ cY * D := by
      have h := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) cY⁻¹) hcY.le
      simpa [D, ne_of_gt hcY] using h
    have hlogev := (isLittleO_log_rpow_atTop ht).bound (show 0 < ctheta / (2 * a) by positivity)
    have hconstev := (tendsto_rpow_atTop ht).eventually
      (eventually_ge_atTop (2 * Real.log D / ctheta))
    have hev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Lstar ≤ L ∧ L0 ≤ L ∧
        Real.log (D * L ^ a) ≤ ctheta * L ^ theta := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop Lstar,
        eventually_ge_atTop L0, hlogev, hconstev] with L hL hstar hzero hlog hconst
      have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hL),
        abs_of_nonneg (Real.rpow_nonneg hLp.le _)] at hlog
      have halog := mul_le_mul_of_nonneg_left hlog ha.le
      have hcancel : a * (ctheta / (2 * a)) = ctheta / 2 := by field_simp
      rw [← mul_assoc, hcancel] at halog
      have hconst' := (div_le_iff₀ hct).mp hconst
      refine ⟨hL, hstar, hzero, ?_⟩
      rw [Real.log_mul (ne_of_gt hD) (ne_of_gt (Real.rpow_pos_of_pos hLp a)), Real.log_rpow hLp]
      nlinarith
    obtain ⟨L, hL, hstar, hzero, hlog⟩ := hev.exists
    have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
    let f : ℝ := L ^ a
    let Y : ℝ := D * f
    have hf : 1 ≤ f := Real.one_le_rpow hL ha.le
    have hfp : 0 < f := lt_of_lt_of_le zero_lt_one hf
    have hY : 1 ≤ Y := by dsimp [Y]; nlinarith
    have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
    have hfc : f ≤ cY * Y := by
      dsimp [Y]
      nlinarith [mul_le_mul_of_nonneg_right hDc hfp.le]
    have hlog2 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    let P : ℝ := Cl * (L ^ (-A0) * Real.log (2 * Y)
      + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * 1 : ℕ) : ℝ) * (((0 : ℝ) + 1) ^ K)⁻¹
          + ((K * 1 : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
        + ((K * 1 : ℕ) : ℝ) ^ K * L ^ (3 * A0)
          * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))
    have hP : 0 < P := by
      dsimp [P]
      have hp1 : 0 < (1 + L ^ (3 * A0)) * f⁻¹ := by positivity
      have hp2 : 0 ≤ L ^ (-A0) * Real.log (2 * Y) := by positivity
      have hp3 : 0 ≤ Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) := by positivity
      have hp4 : 0 ≤ Cd * (Real.sqrt (((K * 1 : ℕ) : ℝ) * (((0 : ℝ) + 1) ^ K)⁻¹
          + ((K * 1 : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
        + ((K * 1 : ℕ) : ℝ) ^ K * L ^ (3 * A0)
          * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ)))) := by positivity
      exact add_pos_of_pos_of_nonneg (mul_pos hCl (by linarith)) hp4
    refine ⟨L, f, Y, 0, 1, ((P ^ 2 : ℝ) : ℂ), hstar, hzero, by norm_num,
      ?_, by norm_num, le_rfl, hY, hfc, hlog, ?_, ?_⟩
    · simpa using Real.one_le_rpow hL hC.le
    · exact_mod_cast (ne_of_gt (pow_pos hP 2))
    · simp only [Nat.cast_zero]
      change ‖((P ^ 2 : ℝ) : ℂ)‖ ≤ P ^ (2 * 1)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg P)]

end M2Proof362
