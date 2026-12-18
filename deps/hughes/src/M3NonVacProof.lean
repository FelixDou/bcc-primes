import MainM3
open Filter Topology
namespace M3Proof

theorem nonvac : MainM3.M3NonVac := by
  intro cY ctheta hcY hctheta
  let d : ℝ := max 0 (-Real.log cY)
  have hd : 0 ≤ d := le_max_left _ _
  have hdlog : -Real.log cY ≤ d := le_max_right _ _
  have hlim : Tendsto (fun L : ℝ => L ^ (-(1 / 10 : ℝ)) + d * L ^ (-(1 / 5 : ℝ)))
      atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 10 : ℝ))).add
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 5 : ℝ))).const_mul d) using 1 <;> simp
  have hev : ∀ᶠ L : ℝ in atTop,
      L ^ (-(1 / 10 : ℝ)) + d * L ^ (-(1 / 5 : ℝ)) < ctheta :=
    (tendsto_order.1 hlim).2 ctheta hctheta
  obtain ⟨L3, hL3⟩ := eventually_atTop.1 hev
  refine ⟨max L3 1, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLp : 0 < L := by linarith
  have hsmall := (hL3 L ((le_max_left _ _).trans hL)).le
  let v : ℝ := L ^ (1 / 10 : ℝ)
  refine ⟨Real.exp (v + d), ?_, ?_, ?_⟩
  · exact Real.one_le_exp (by dsimp [v]; positivity)
  · have hc : (1 : ℝ) ≤ cY * Real.exp d := by
      calc
        1 = Real.exp (Real.log cY + (-Real.log cY)) := by simp
        _ ≤ Real.exp (Real.log cY + d) := Real.exp_le_exp.mpr (by linarith)
        _ = cY * Real.exp d := by rw [Real.exp_add, Real.exp_log hcY]
    calc
      Real.exp (L ^ (1 / 10 : ℝ)) ≤ Real.exp v * (cY * Real.exp d) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (Real.exp_pos v).le
      _ = cY * Real.exp (v + d) := by rw [Real.exp_add]; ring
  · rw [Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_right hsmall (Real.rpow_pos_of_pos hLp (1 / 5 : ℝ)).le
    have h10 : L ^ (-(1 / 10 : ℝ)) * L ^ (1 / 5 : ℝ) = v := by
      rw [← Real.rpow_add hLp]
      congr 1
      norm_num
    have h20 : L ^ (-(1 / 5 : ℝ)) * L ^ (1 / 5 : ℝ) = 1 := by
      rw [← Real.rpow_add hLp]
      norm_num
    calc
      v + d = (L ^ (-(1 / 10 : ℝ)) + d * L ^ (-(1 / 5 : ℝ))) * L ^ (1 / 5 : ℝ) := by
        rw [add_mul, mul_assoc, h10, h20, mul_one]
      _ ≤ ctheta * L ^ (1 / 5 : ℝ) := hmul
end M3Proof
