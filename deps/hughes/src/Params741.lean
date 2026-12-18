import MsInvLParts
namespace Params741
open ArcsMSCore ArcsMSInvL

/-- Explicit witnesses also work at A = 0. -/
theorem explicit_params (A : ℝ) (hA : 0 ≤ A) (X : ℝ) (hX : 8 ≤ X)
    (q : ℕ) (hq : 1 ≤ q) (hqpow : (q : ℝ) ≤ Real.log X ^ A) :
    0 < dlt q X ∧ dlt q X ≤ 1 / 10 ∧
    8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 ≤
      (8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5) * Real.log X ^ (5 : ℝ) ∧
    1 + 4 / dlt q X ≤
      (8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5) * Real.log X ^ (5 : ℝ) := by
  have hXpos : 0 < X := by linarith
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  let L := Real.log X
  let Q := Real.log ((q : ℝ) + 2)
  let T := Real.log (3 * X)
  let D := (10.5 : ℝ) * Q + 61.5 * T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ)
  have he2 : Real.exp 2 < (8 : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hep := Real.exp_pos (1 : ℝ)
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [heq]
    nlinarith
  have hL2 : 2 ≤ L := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hLp : 0 < L := by linarith
  have hQ1 : 1 ≤ Q := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((q : ℝ) + 2) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hQp : 0 < Q := by linarith
  have hTL : L ≤ T := Real.log_le_log hXpos (by linarith)
  have hT2 : 2 ≤ T := le_trans hL2 hTL
  have hTp : 0 < T := by linarith
  have hlogTp : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hTp]
  have hmix : T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ) ≤ T := by
    calc
      T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ) ≤
          T ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogTp hlogT (by norm_num))
          (Real.rpow_nonneg hTp.le _)
      _ = T := by rw [← Real.rpow_add hTp]; norm_num
  have hmixpos : 0 ≤ T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ) := by positivity
  have hD10 : 10 ≤ D := by dsimp [D]; nlinarith
  have hDp : 0 < D := by linarith
  have hDupper : D ≤ (123 / 2 : ℝ) * Hq q X := by
    change 10.5 * Q + 61.5 * T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ) ≤
      (123 / 2 : ℝ) * (Q + T)
    nlinarith
  have hdpos : 0 < dlt q X := by change 0 < 1 / D; positivity
  have hdsmall : dlt q X ≤ 1 / 10 := by
    change 1 / D ≤ 1 / 10
    exact one_div_le_one_div_of_le (by norm_num) hD10
  have hH : 1 ≤ Hq q X := by change 1 ≤ Q + T; linarith
  have hHp : 0 < Hq q X := by linarith
  have hzD : 1 + 4 / dlt q X = 1 + 4 * D := by
    change 1 + 4 / (1 / D) = 1 + 4 * D
    simp
  have hZ1 : 1 ≤ 1 + 4 / dlt q X := by
    have hh : 0 ≤ 4 / dlt q X := by positivity
    linarith
  have hZ : 1 + 4 / dlt q X ≤ 247 * Hq q X := by rw [hzD]; linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hlogq : Real.log (q : ℝ) ≤ A * Real.log L := by
    have hh := Real.log_le_log hqpos hqpow
    rwa [Real.log_rpow hLp] at hh
  have hQupper : Q ≤ Real.log 3 + Real.log (q : ℝ) := by
    calc Real.log ((q : ℝ) + 2) ≤ Real.log (3 * (q : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3 + Real.log (q : ℝ) :=
        Real.log_mul (by norm_num) (ne_of_gt hqpos)
  have hTeq : T = Real.log 3 + L := Real.log_mul (by norm_num) (ne_of_gt hXpos)
  have hlogL : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLp]
  have hAL : A * Real.log L ≤ A * L := mul_le_mul_of_nonneg_left hlogL hA
  have hHL : Hq q X ≤ (A + 3) * L := by
    change Q + T ≤ (A + 3) * L
    rw [hTeq]
    nlinarith
  have hbig : 8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 ≤
      (8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5) * Real.log X ^ (5 : ℝ) := by
    calc
      8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 ≤
          8 * (400 * Hq q X) ^ 2 * (247 * Hq q X) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hZ 3) (by positivity)
      _ = (8 * 400 ^ 2 * 247 ^ 3) * Hq q X ^ 5 := by ring
      _ ≤ (8 * 400 ^ 2 * 247 ^ 3) * ((A + 3) * L) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHp.le hHL 5) (by norm_num)
      _ = (8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5) * L ^ 5 := by ring
      _ = _ := by norm_num [L, Real.rpow_natCast]
  have hU1 : 1 ≤ (400 * Hq q X) ^ 2 := by nlinarith [sq_nonneg (400 * Hq q X - 1)]
  have hZ3 : 1 + 4 / dlt q X ≤ (1 + 4 / dlt q X) ^ 3 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hZ1) (sq_nonneg (1 + 4 / dlt q X))
    nlinarith [sq_nonneg (1 + 4 / dlt q X - 1)]
  have hZ3p : 0 ≤ (1 + 4 / dlt q X) ^ 3 := by positivity
  have hsmall : 1 + 4 / dlt q X ≤
      8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right hU1 hZ3p
    nlinarith
  exact ⟨hdpos, hdsmall, hbig, hsmall.trans hbig⟩

theorem params : ParamsInvL := by
  intro A hA
  refine ⟨5, 8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5, 8, le_rfl, ?_⟩
  intro X hX q hq hqpow
  exact explicit_params A hA.le X hX q hq hqpow

end Params741
