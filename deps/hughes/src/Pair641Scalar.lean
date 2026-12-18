import Pair641Defs

namespace PairBound641
open Classical

lemma log21_lt_four : Real.log (21:ℝ) < 4 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 4
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma log_cube_scale (X U : ℝ) (hX : 1 < X)
    (hU : 1 ≤ U) (hUX : U ≤ 21*X) :
    0 ≤ 1+Real.log U ∧ (1+Real.log U)^3 ≤ (5+Real.log X)^3 := by
  have hp : 0 ≤ 1+Real.log U := by linarith [Real.log_nonneg hU]
  refine ⟨hp, pow_le_pow_left₀ hp ?_ 3⟩
  have hl := Real.log_le_log (by linarith : 0 < U) hUX
  rw [Real.log_mul (by norm_num : (21:ℝ) ≠ 0) (by linarith : X ≠ 0)] at hl
  linarith [log21_lt_four]

lemma power_scale (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hYX : Y^4 ≤ X) :
    (21*X)^(3/4:ℝ) ≤ 10*(X/Y) := by
  have hyroot : Y ≤ X^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ Y^4) hYX (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul hY.le 4 (1/4:ℝ)] at h
    norm_num at h
    exact h
  have hprod : X^(3/4:ℝ) * Y ≤ X := by
    calc
      _ ≤ X^(3/4:ℝ) * X^(1/4:ℝ) := mul_le_mul_of_nonneg_left hyroot (Real.rpow_nonneg hX.le _)
      _ = X := by rw [← Real.rpow_add hX]; norm_num
  have hsmall : X^(3/4:ℝ) ≤ X/Y := (le_div_iff₀ hY).mpr hprod
  have hconst : (21:ℝ)^(3/4:ℝ) ≤ 10 := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 21^3)
      (by norm_num : (21:ℝ)^3 ≤ 10^4) (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 21) 3 (1/4:ℝ),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10) 4 (1/4:ℝ)] at h
    norm_num at h ⊢
    exact h
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 21) hX.le]
  exact mul_le_mul hconst hsmall (Real.rpow_nonneg hX.le _) (by norm_num)

lemma shifted_square_bound (hTau1 : EngineHeadPlan.Tau1)
    (X Y : ℝ) (ν : ℤ) (l : ℕ)
    (hX : 1 < X) (hY : 1 ≤ Y) (hYX : Y^4 ≤ X)
    (hνX : |(ν:ℝ)| < X) (hl : 1 ≤ l) (hlY : (l:ℝ) ≤ 4*Y)
    (hgcd : Int.gcd (l:ℤ) ν = 1) :
    (∑ h ∈ Finset.Icc 1 ⌊5*X/Y⌋₊, tau (((l:ℤ)*(h:ℤ)-ν).toNat)^2) ≤
      60*(X/Y)*(5+Real.log X)^3 := by
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 < X := by linarith
  have hYX' : Y ≤ X := by
    have h1 : Y ≤ Y^4 := by nlinarith [sq_nonneg (Y^2-1), sq_nonneg (Y-1)]
    exact h1.trans hYX
  have hXY : 1 ≤ X/Y := (le_div_iff₀ hY0).mpr (by simpa using hYX')
  let H : ℕ := ⌊5*X/Y⌋₊
  have hH : (H:ℝ) ≤ 5*X/Y := Nat.floor_le (by positivity)
  rw [mul_div_assoc] at hH
  have hH1 : 1 ≤ H := (Nat.le_floor_iff (by positivity)).mpr (by
    have : 1 ≤ 5*X/Y := by rw [mul_div_assoc]; nlinarith
    simpa using this)
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hH1r : (1:ℝ) ≤ H := by exact_mod_cast hH1
  have hU1 : 1 ≤ (l:ℝ)*(H:ℝ)+|(ν:ℝ)| := by
    nlinarith [abs_nonneg (ν:ℝ)]
  have hU : (l:ℝ)*(H:ℝ)+|(ν:ℝ)| ≤ 21*X := by
    have hm := mul_le_mul hlY hH (Nat.cast_nonneg H) (by positivity : 0 ≤ 4*Y)
    have he : 4*Y*(5*(X/Y)) = 20*X := by field_simp; ring
    rw [he] at hm
    linarith
  have hp := (Real.rpow_le_rpow (by positivity) hU (by norm_num : (0:ℝ) ≤ 3/4)).trans
    (power_scale X Y hX0 hY0 hYX)
  have hlog := log_cube_scale X _ hX hU1 hU
  have hc := hlog.2
  have hc0 : 0 ≤ (1+Real.log ((l:ℝ)*(H:ℝ)+|(ν:ℝ)|))^3 := pow_nonneg hlog.1 3
  have hsum := hTau1 l H ν hl hgcd
  change (∑ h ∈ Finset.Icc 1 H, tau (((l:ℤ)*(h:ℤ)-ν).toNat)^2) ≤ _ at hsum
  apply hsum.trans
  calc
    _ ≤ (60*(X/Y)) * (5+Real.log X)^3 := by
      apply mul_le_mul _ hc hc0
        (by positivity)
      nlinarith
    _ = _ := rfl

lemma unshifted_square_bound (hTau2 : Tau2Stmt.Tau2) (X : ℝ) (hX : 1 < X) :
    (∑ j ∈ Finset.Icc 1 ⌊4*X⌋₊, (tau j)^2) ≤ 4*X*(5+Real.log X)^3 := by
  have h := hTau2 (4*X) (by linarith)
  apply h.trans
  exact mul_le_mul_of_nonneg_left
    (log_cube_scale X (4*X) hX (by linarith) (by linarith)).2 (by linarith)

end PairBound641
