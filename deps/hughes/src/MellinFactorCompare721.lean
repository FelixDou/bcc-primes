import MsPlan

namespace MellinWork721

lemma exp_one_sixteenth_le : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
  have h := Real.add_one_le_exp (-1 / 16 : ℝ)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 / 16 : ℝ)).le
  rw [← Real.exp_add] at h'
  norm_num at h'
  linarith

theorem euler_factor_compare (lam : ℝ) (hlam : 1 ≤ lam) (p : ℕ) (hp : p.Prime)
    (hpl : Real.log (p : ℝ) ≤ lam) :
    (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹ ≤
      (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ *
        Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p)) := by
  let alpha : ℝ := 1 / (16 * lam)
  let beta : ℝ := 1 / lam
  let a : ℝ := (p : ℝ) ^ (-1 + alpha)
  let b : ℝ := (p : ℝ) ^ (-1 - beta)
  let d : ℝ := (alpha + beta) * Real.log (p : ℝ)
  have hlampos : 0 < lam := by linarith
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  have hbeta : 0 < beta := by dsimp [beta]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hpa : (p : ℝ) ^ alpha ≤ 16 / 15 := by
    rw [Real.rpow_def_of_pos hpR]
    apply le_trans _ exp_one_sixteenth_le
    apply Real.exp_le_exp.mpr
    calc
      Real.log (p : ℝ) * alpha ≤ lam * alpha := mul_le_mul_of_nonneg_right hpl halpha.le
      _ = 1 / 16 := by dsimp [alpha]; field_simp
  have haid : a = (p : ℝ) ^ alpha / p := by
    dsimp [a]
    rw [show -1 + alpha = alpha - 1 by ring, Real.rpow_sub hpR, Real.rpow_one]
  have ha : a ≤ (16 / 15 : ℝ) / p := by
    rw [haid]
    exact div_le_div_of_nonneg_right hpa hpR.le
  have ha8 : a ≤ 8 / 15 := ha.trans ((div_le_iff₀ hpR).mpr (by nlinarith))
  have ha0 : 0 ≤ a := Real.rpow_nonneg hpR.le _
  have hba : b ≤ a := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hda : 0 < 1 - a := by linarith
  have hdb : 0 < 1 - b := by linarith
  have hbid : b = a * Real.exp (-d) := by
    dsimp [b, a, d]
    rw [Real.rpow_def_of_pos hpR, Real.rpow_def_of_pos hpR, ← Real.exp_add]
    congr 1
    ring
  have hab : a - b ≤ a * d := by
    have h := Real.add_one_le_exp (-d)
    have h' := mul_le_mul_of_nonneg_left h ha0
    rw [← hbid] at h'
    nlinarith
  have hv : (a - b) / (1 - a) ≤ (16 / 7 : ℝ) * d / p := by
    apply (div_le_iff₀ hda).mpr
    calc
      a - b ≤ a * d := hab
      _ ≤ ((16 / 15 : ℝ) / p) * d := mul_le_mul_of_nonneg_right ha hd
      _ = ((16 / 7 : ℝ) * d / p) * (7 / 15) := by ring
      _ ≤ ((16 / 7 : ℝ) * d / p) * (1 - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hv' : (a - b) / (1 - a) ≤ (17 / (7 * lam)) * (Real.log (p : ℝ) / p) := by
    convert hv using 1
    dsimp [d, alpha, beta]
    field_simp
    ring
  have hratio : (1 - b) / (1 - a) ≤
      Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p)) := by
    calc
      _ = (a - b) / (1 - a) + 1 := by field_simp; ring
      _ ≤ Real.exp ((a - b) / (1 - a)) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr hv'
  change (1 - a)⁻¹ ≤ (1 - b)⁻¹ * _
  calc
    _ = (1 - b)⁻¹ * ((1 - b) / (1 - a)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hdb.le)

end MellinWork721
