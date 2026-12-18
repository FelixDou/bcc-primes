import MalEstimate773

namespace MalWork773
open ArcsAL Complex Finset

theorem malPoint : ArcsALPlan.MalPoint := by
  intro hMellin B A κ hB hA hκ hκ1
  obtain ⟨Km, xm, hm⟩ := hMellin (1/6) B 3 κ A (by norm_num) hB (by norm_num) hκ hκ1 hA
  obtain ⟨xr, hxr⟩ := Filter.eventually_atTop.mp (eventually_ranges B κ hB hκ1)
  refine ⟨2*max Km 0, max 1 (max xm xr), by positivity, le_max_left _ _, ?_⟩
  intro x hx M t q s0 χ α hM hMx hq hqb hs0 hs0p hAdm ht
  have hxm : xm ≤ x := (le_max_left xm xr).trans ((le_max_right 1 (max xm xr)).trans hx)
  have hxxr : xr ≤ x := (le_max_right xm xr).trans ((le_max_right 1 (max xm xr)).trans hx)
  obtain ⟨hx2, hlog, hqZ, hU⟩ := hxr x hxxr
  have hxpos : 0 < x := by linarith
  have hs0pos : 0 < s0 := hs0
  have hS := s0_smooth (Real.exp (Real.log x^(1-κ))) q s0 hq (hqb.trans_lt hqZ) hs0p
  obtain ⟨v, M1, M2, g, hv, hM1, h12, hM2, hg, hα⟩ := hAdm
  have hf := frequency_bound x t v hx2 ht hv
  have hb := block_bound x κ M M1 M2 (t+v) A Km q χ hM hMx hM1 hM2 (by linarith) hU
    (fun D hD hD2 a b ha hb => by
      exact hm x hxm D hD hD2 a b ha hb q χ hq hqb (t+v) hf)
  rw [mal_source x κ M t q s0 χ α v M1 M2 g hM hM1 hα,
    reindex_source (Real.exp (Real.log x^(1-κ))) (x^(1/5 : ℝ)) M M1 M2 s0 q χ g (t+v)
      hM hM2 (Real.rpow_nonneg hxpos.le _) hs0pos hS]
  exact assemble_bound x κ M M1 M2 (t+v) A Km q s0 χ g hM hMx hxpos hlog hs0pos hg hb

end MalWork773
