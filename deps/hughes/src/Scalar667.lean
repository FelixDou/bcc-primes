import Mathlib

namespace SparseArith667

theorem log_budget (A B t C d L U s q r : ℝ) (j : ℕ)
    (hA : 0 < A) (hC : 1 ≤ C) (hl : 2 ≤ Real.log L)
    (hUdef : U = L + B * Real.log L + d) (hU : U ≤ 2 * L)
    (hs : s ≤ U) (hq : C * Real.log L ≤ q) (hqu : q ≤ L ^ t + Real.log 2)
    (hqr : q = Real.log 2 + r)
    (hjl : (j : ℝ) * q ≤ s) (hju : s < ((j : ℝ) + 1) * q)
    (hE : ((2 * A + 1) * B + 2 * C) * Real.log L +
        ((2 * A + 1) * d + C * Real.log 420) +
        4 * Real.log 2 * L / Real.log L + C * L ^ t ≤ L) :
    Real.log 210 + s + 2 * Real.log L +
      (j : ℝ) * Real.log L + (j : ℝ) * q - 2 * (j : ℝ) * r ≤
      (2 * A + 2) * L / C - 2 * A * (j : ℝ) * Real.log L := by
  have hCp : 0 < C := by linarith
  have hlp : 0 < Real.log L := by linarith
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjp : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlead : (j : ℝ) * C * Real.log L ≤ U := by
    calc
      (j : ℝ) * C * Real.log L = (j : ℝ) * (C * Real.log L) := by ring
      _ ≤ (j : ℝ) * q := mul_le_mul_of_nonneg_left hq hjp
      _ ≤ U := hjl.trans hs
  have hlead' := mul_le_mul_of_nonneg_left hlead (show 0 ≤ 2 * A + 1 by linarith)
  have herr : 2 * Real.log 2 * C * (j : ℝ) ≤ 4 * Real.log 2 * L / Real.log L := by
    apply (le_div_iff₀ hlp).mpr
    nlinarith [mul_le_mul_of_nonneg_left (hlead.trans hU) (show 0 ≤ 2 * Real.log 2 by positivity)]
  have hround := mul_le_mul_of_nonneg_left hju.le hCp.le
  have hqu' := mul_le_mul_of_nonneg_left hqu hCp.le
  have hlog : Real.log 420 = Real.log 210 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (210 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hCp).mpr
  rw [hlog] at hE
  rw [hUdef] at hlead'
  rw [hqr] at hround hqu'
  rw [hqr]
  nlinarith

theorem factorial_bound (j : ℕ) (L : ℝ) (hj : (j : ℝ) ≤ L) :
    (j.factorial : ℝ) ≤ L ^ j := by
  calc
    (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    _ ≤ L ^ j := pow_le_pow_left₀ (Nat.cast_nonneg j) hj j

theorem prefactor_bound (L T : ℝ) (N : ℕ) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hN : (N : ℝ) ≤ T) (hlog : 0 ≤ Real.log (N : ℝ))
    (hlogu : Real.log (N : ℝ) ≤ 2 * L) :
    3 * ((T / 2 + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
      (1 + 2 * Real.log (N : ℝ))) ≤ 210 * T * L ^ 2 := by
  have hT0 : 0 ≤ T := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hfirst : T / 2 + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 14 * T * L := by
    have hm := mul_le_mul hN (show 1 + Real.log (N : ℝ) ≤ 1 + 2 * L by linarith)
      (show 0 ≤ 1 + Real.log (N : ℝ) by linarith) hT0
    nlinarith [mul_le_mul_of_nonneg_left hL hT0]
  have hsecond : 1 + 2 * Real.log (N : ℝ) ≤ 5 * L := by linarith
  have hm := mul_le_mul hfirst hsecond
    (show 0 ≤ 1 + 2 * Real.log (N : ℝ) by linarith)
    (show 0 ≤ 14 * T * L by positivity)
  nlinarith

theorem power_log (L T P : ℝ) (j : ℕ) (hL : 0 < L) (hT : 0 < T) (hP : 0 < P) :
    Real.log (210 * T * L ^ 2 * (L ^ j * (2 * P) ^ j / P ^ (2 * j))) =
      Real.log 210 + Real.log T + 2 * Real.log L +
        (j : ℝ) * Real.log L + (j : ℝ) * Real.log (2 * P) -
        2 * (j : ℝ) * Real.log P := by
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
  ring

end SparseArith667
