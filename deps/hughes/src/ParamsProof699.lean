import ParamsError699

namespace Params699
open ArcsZSRoute

lemma height_threshold (e : ℝ) (he : 0 < e) (he400 : e ≤ 1 / 400) :
    ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N → 1 ≤ N ∧ 3 + Tp e N ≤ N ^ (1 / 3 : ℝ) := by
  have hgap : 0 < (1 / 3 : ℝ) - e := by linarith
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hgap) 4
  refine ⟨max 1 M, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 M) hN
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hfour : 4 ≤ N ^ ((1 / 3 : ℝ) - e) := hM N (le_trans (le_max_right 1 M) hN)
  have hT1 : 1 ≤ N ^ e := Real.one_le_rpow hN1 he.le
  refine ⟨hN1, ?_⟩
  unfold Tp
  calc
    3 + N ^ e ≤ 4 * N ^ e := by linarith
    _ ≤ N ^ ((1 / 3 : ℝ) - e) * N ^ e :=
      mul_le_mul_of_nonneg_right hfour (by positivity)
    _ = N ^ (1 / 3 : ℝ) := by rw [power_prod N _ _ hN0]; congr 1; ring

/-- Params, the paper lines 1094–1098, exactly as frozen on n44. -/
theorem params : ArcsZSRoute.Params := by
  intro δ C0 hδ hC
  obtain ⟨he, he400, hq⟩ := eta_data δ C0 hδ hC
  refine ⟨he, he400, ?_⟩
  obtain ⟨M, hM⟩ := height_threshold (eta δ C0) he he400
  obtain ⟨X, hX⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hδ) M
  refine ⟨errConst (eta δ C0) (C0 / δ), max 1 X, ?_⟩
  intro x hx N u y hxN hu huX hy hyN
  have hx1 : 1 ≤ x := le_trans (le_max_left 1 X) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hMx : M ≤ x ^ δ := hX x (le_trans (le_max_right 1 X) hx)
  obtain ⟨hN, hheight⟩ := hM N (le_trans hMx hxN)
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hA : 0 ≤ C0 / δ := (div_pos hC hδ).le
  have hpow : x ^ C0 ≤ N ^ (C0 / δ) := by
    calc
      x ^ C0 = (x ^ δ) ^ (C0 / δ) := by
        rw [← Real.rpow_mul hx0.le]
        congr 1
        field_simp
      _ ≤ N ^ (C0 / δ) := Real.rpow_le_rpow (by positivity) hxN hA
  have hu0 : 0 < u := lt_trans (Real.rpow_pos_of_pos hN0 _) hu
  refine ⟨hN, Real.rpow_pos_of_pos hN0 _, ?_, Real.rpow_pos_of_pos hN0 _,
    le_trans hheight hu.le, ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  · exact err_bound (eta δ C0) (C0 / δ) N u y he he400 hA hN hu0
      (le_trans huX hpow) hy hyN hq

end Params699
