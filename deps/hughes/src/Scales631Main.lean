import Scales631Scalar

namespace Scales631
open Reg Dirty Engine EngineRoot

/-- The exact audited target; all choices are uniform over the varying datum. -/
theorem main : EngineHeadPlan.Scales := by
  intro K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hc hκ hθ hparam hCflat hcY hcθ
  have hs : θ + κ < 1 := by linarith
  obtain ⟨L0, hL01, hscalar⟩ := scalar_scales K0 κ θ cθ hκ hθ hs hcθ.le
  refine ⟨Real.exp L0, ?_⟩
  intro x hx X hX k M N hroot hJ hN hMN
  have hxpos : 0 < x := (Real.exp_pos L0).trans_le hx
  have hL : L0 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos L0) hx
    simpa only [Real.log_exp] using hh
  have hL1 : 1 ≤ Real.log x := hL01.trans hL
  obtain ⟨n, hn, hstrict, hbudget⟩ :=
    hscalar (Real.log x) hL X.J hroot.1.2.2.2.1
  have hY1 : 1 ≤ k.Y := hroot.1.2.2.2.2.1
  have hYpos : 0 < k.Y := by linarith
  have htwo : (2 : ℝ) ^ n * k.Y ≤ x ^ (1/6 : ℝ) := by
    calc
      (2 : ℝ) ^ n * k.Y = Real.exp ((n : ℝ) * Real.log 2 + Real.log k.Y) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.exp_log hYpos]
      _ ≤ Real.exp (Real.log x / 6) := Real.exp_le_exp.mpr (by linarith [hroot.2.2.1])
      _ = x ^ (1/6 : ℝ) := by rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
  refine ⟨⟨n, hn, ?_, ?_⟩, ?_⟩
  · by_cases hM : 0 ≤ M
    · calc
        (2 : ℝ) ^ n * k.Y * M ≤ N * M := mul_le_mul_of_nonneg_right (htwo.trans hN) hM
        _ = M * N := mul_comm _ _
        _ ≤ x ^ (2 : ℝ) := hMN
    · have hM0 : M ≤ 0 := le_of_lt (lt_of_not_ge hM)
      calc
        (2 : ℝ) ^ n * k.Y * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hM0
        _ ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hxpos.le _
  · intro G hG D hD
    have hcap := omission_cap hG
      (fun q : Site X => prime_cap hroot q.1 q.2.1 q.2.2) hD
    have hreal : (D : ℝ) < (2 : ℝ) ^ n := by
      calc
        (D : ℝ) ≤ Real.exp ((K0 : ℝ) * (X.J + 1) * Real.log x ^ θ) := by
          simpa only [hX] using hcap
        _ < Real.exp ((n : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hstrict
        _ = (2 : ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast hreal
  · intro i p hp
    calc
      (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := prime_cap hroot i p hp
      _ ≤ Real.exp (Real.log x ^ (1-κ)) := Real.exp_le_exp.mpr
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))

end Scales631
