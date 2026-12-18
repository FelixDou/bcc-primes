import RoughPins

namespace VPProof923

lemma exp_sqrt_bound (A c L : ℝ) (hA : 0 < A) (hc : 0 < c) (hL : 0 < L) :
    Real.exp (-c * Real.sqrt L) ≤
      Real.exp (-2 * A * Real.log (c / (2 * A))) * L ^ (-A) := by
  let d : ℝ := c / (2 * A)
  have hd : 0 < d := div_pos hc (mul_pos (by norm_num) hA)
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hlog := Real.log_le_self (mul_pos hd hs).le
  rw [Real.log_mul hd.ne' hs.ne', Real.log_sqrt hL.le] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * A by positivity)
  have hid : (2 * A) * d = c := by dsimp [d]; field_simp
  have hexp : -c * Real.sqrt L ≤ -2 * A * Real.log d + Real.log L * (-A) := by
    nlinarith [hmul, hid]
  calc
    Real.exp (-c * Real.sqrt L) ≤
        Real.exp (-2 * A * Real.log d + Real.log L * (-A)) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (-2 * A * Real.log (c / (2 * A))) * L ^ (-A) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hL]

theorem vp_to_pnt : RoughPins.VPtoPNT := by
  intro hVP
  obtain ⟨c, C, hc, hC⟩ := hVP
  intro A hA
  let K : ℝ := Real.exp (-2 * A * Real.log (c / (2 * A)))
  refine ⟨max C 0 * K, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hdecay := exp_sqrt_bound A c (Real.log x) hA hc hL
  have hmax : 0 ≤ max C 0 := le_max_right _ _
  calc
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)|
        ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := hC x hx
    _ ≤ max C 0 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hx0) (Real.exp_pos _).le
    _ ≤ max C 0 * x * (K * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_left hdecay (mul_nonneg hmax hx0)
    _ = (max C 0 * K) * x * Real.log x ^ (-A) := by ring

end VPProof923
