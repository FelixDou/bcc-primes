import RootEdgeErrorAbsorption487

open Filter Topology

namespace ErrorAbsorptionProof510
open RootEdge487

/-- Any affine expression in a sublinear real power is eventually below a positive linear term. -/
lemma sublinear_bound (q a b ε : ℝ) (hq : q < 1) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, a * L ^ q + b ≤ ε * L := by
  have ht : Tendsto (fun L : ℝ => a * L ^ (-(1-q)) + b * L ^ (-(1:ℝ)))
      atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < 1-q by linarith)).const_mul a).add
      ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1 by norm_num)).const_mul b)
    simpa using h
  have hb := ht.eventually (gt_mem_nhds hε)
  filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with L hL hL1
  have hLp : 0 < L := by linarith
  have he1 : L ^ (-(1-q)) * L = L ^ q := by
    calc L ^ (-(1-q)) * L = L ^ (-(1-q)) * L ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = L ^ q := by rw [← Real.rpow_add hLp]; congr 1; ring
  have he2 : L ^ (-(1:ℝ)) * L = 1 := by
    calc L ^ (-(1:ℝ)) * L = L ^ (-(1:ℝ)) * L ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = 1 := by rw [← Real.rpow_add hLp]; norm_num
  have h := mul_le_mul_of_nonneg_right hL.le hLp.le
  simpa only [add_mul, mul_assoc, he1, he2, mul_one] using h

/-- Both exponentially decaying terms are at most half the target, with a common threshold. -/
theorem errorAbsorption : RootEdge487.ErrorAbsorption := by
  intro F hF C0 hC0
  have hq : u F < 1 := by
    have hκ := hF.2.2.1
    have hθ := hF.2.2.2.1
    have hbudget := hF.2.2.2.2.1
    unfold u
    linarith
  have hC0p : 0 < C0 := by linarith
  have ev1 := sublinear_bound (u F) (CM F + 12 * alpha) (Real.log (128 * C0))
    (1/1200 - 1/4000) hq (by norm_num)
  have ev2 := sublinear_bound (u F) (CM F + CB F) (Real.log 2)
    (1/3600 - 1/4000) hq (by norm_num)
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp (ev1.and ev2)
  refine ⟨max 2 (Real.exp L0), le_max_left _ _, ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxp : 0 < x := by linarith
  have hlog : L0 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hxp).mpr
    exact le_trans (le_max_right _ _) hx
  obtain ⟨he1, he2⟩ := hL0 (Real.log x) hlog
  have hb1 : Real.log (128 * C0) +
      (CM F + 12 * alpha) * Real.log x ^ u F - Real.log x / 1200 ≤
      -(Real.log x) / 4000 := by linarith
  have hb2 : Real.log 2 + (CM F + CB F) * Real.log x ^ u F - Real.log x / 3600 ≤
      -(Real.log x) / 4000 := by linarith
  have ht1 : 128 * C0 * Real.exp (CM F * Real.log x ^ u F) *
      Real.exp (12 * alpha * Real.log x ^ u F) * Real.exp (-(Real.log x) / 1200) ≤
      Real.exp (-(Real.log x) / 4000) := by
    calc _ = Real.exp (Real.log (128 * C0) +
          (CM F + 12 * alpha) * Real.log x ^ u F - Real.log x / 1200) := by
            have he : Real.log (128 * C0) +
                (CM F + 12 * alpha) * Real.log x ^ u F - Real.log x / 1200 =
                ((Real.log (128 * C0) + CM F * Real.log x ^ u F) +
                  12 * alpha * Real.log x ^ u F) + (-(Real.log x) / 1200) := by ring
            rw [he]
            simp only [Real.exp_add, Real.exp_log (by positivity : 0 < 128 * C0)]
      _ ≤ _ := Real.exp_le_exp.mpr hb1
  have ht2 : 2 * Real.exp (CM F * Real.log x ^ u F) *
      Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600) ≤
      Real.exp (-(Real.log x) / 4000) := by
    calc _ = Real.exp (Real.log 2 + (CM F + CB F) * Real.log x ^ u F - Real.log x / 3600) := by
            have he : Real.log 2 + (CM F + CB F) * Real.log x ^ u F - Real.log x / 3600 =
                ((Real.log 2 + CM F * Real.log x ^ u F) + CB F * Real.log x ^ u F) +
                  (-(Real.log x) / 3600) := by ring
            rw [he]
            simp only [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := Real.exp_le_exp.mpr hb2
  rw [Real.rpow_def_of_pos hxp]
  have he : Real.log x * (-(1 / 4000 : ℝ)) = -(Real.log x) / 4000 := by ring
  rw [he]
  nlinarith [ht1, ht2]

end ErrorAbsorptionProof510
