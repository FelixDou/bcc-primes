import RoughPins

namespace NonVacProof923

lemma two_z_le (k x : ℝ) (hk : 0 < k)
    (hx : Real.exp (max ((10 : ℝ) ^ (1 / k)) 10) ≤ x) :
    2 * Rough.Zc x k ≤ x ^ (1 / 5 : ℝ) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL := (Real.le_log_iff_exp_le hxpos).2 hx
  have hL10 : 10 ≤ Real.log x := (le_max_right _ _).trans hL
  have hLpos : 0 < Real.log x := by linarith
  have hthreshold : (10 : ℝ) ^ (1 / k) ≤ Real.log x :=
    (le_max_left _ _).trans hL
  have hten : ((10 : ℝ) ^ (1 / k)) ^ k = 10 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    rw [one_div_mul_cancel hk.ne', Real.rpow_one]
  have hpower : 10 ≤ Real.log x ^ k := by
    rw [← hten]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hthreshold hk.le
  have hsmall : Real.log x ^ (1 - k) ≤ Real.log x / 10 := by
    rw [Real.rpow_sub hLpos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hLpos.le (by norm_num) hpower
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hexponent : Real.log 2 + Real.log x ^ (1 - k) ≤ Real.log x * (1 / 5) := by
    linarith
  calc
    2 * Rough.Zc x k = Real.exp (Real.log 2 + Real.log x ^ (1 - k)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rfl
    _ ≤ Real.exp (Real.log x * (1 / 5)) := Real.exp_le_exp.mpr hexponent
    _ = x ^ (1 / 5 : ℝ) := (Real.rpow_def_of_pos hxpos _).symm

lemma prime_between (k x : ℝ) (hk : 0 < k)
    (hx : Real.exp (max ((10 : ℝ) ^ (1 / k)) 10) ≤ x) :
    ∃ p : ℕ, p.Prime ∧ Rough.Zc x k < (p : ℝ) ∧ (p : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL := (Real.le_log_iff_exp_le hxpos).2 hx
  have hLpos : 0 < Real.log x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10)
    ((le_max_right _ _).trans hL)
  have hZ : 1 ≤ Rough.Zc x k := by
    unfold Rough.Zc
    exact Real.one_le_exp (Real.rpow_nonneg hLpos.le _)
  have hZ0 : 0 ≤ Rough.Zc x k := by linarith
  have hfloor : 1 ≤ ⌊Rough.Zc x k⌋₊ := Nat.le_floor (by simpa using hZ)
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul
    ⌊Rough.Zc x k⌋₊ (by omega)
  refine ⟨p, hp, (Nat.floor_lt hZ0).1 hl, ?_⟩
  calc
    (p : ℝ) ≤ 2 * (⌊Rough.Zc x k⌋₊ : ℝ) := by exact_mod_cast hu
    _ ≤ 2 * Rough.Zc x k := mul_le_mul_of_nonneg_left (Nat.floor_le hZ0) (by norm_num)
    _ ≤ x ^ (1 / 5 : ℝ) := two_z_le k x hk hx

theorem non_vacuity : RoughPins.NonVac := by
  constructor
  · intro k hk
    refine ⟨Real.exp (max ((10 : ℝ) ^ (1 / k)) 10), ?_⟩
    intro x hx
    obtain ⟨p, _, hl, hu⟩ := prime_between k x hk hx
    exact hl.trans_le hu
  constructor
  · intro k hk
    exact ⟨Real.exp (max ((10 : ℝ) ^ (1 / k)) 10), fun x hx => prime_between k x hk hx⟩
  · intro k x hk hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hx
    have hLpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
    have hpow : Real.log x ≤ Real.log x ^ (1 - k) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 : ℝ) ≤ 1 - k by linarith)
    rw [Real.rpow_def_of_pos hxpos]
    unfold Rough.Zc
    apply Real.exp_le_exp.mpr
    linarith

end NonVacProof923
