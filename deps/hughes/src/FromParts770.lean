import ArcL2Plan

/-! unit audit: ArcsALPlan.ArcL2FromParts (n24) is provable from exactly its visible hypotheses.
Local check only, not a gate submission (the pins gate has not passed). -/

namespace Audit770FromParts

open ArcsMV ArcsAL ArcsALPlan

theorem fromParts : ArcsALPlan.ArcL2FromParts := by
  intro hAdm hSmall hSparse hBand hZ
  intro Bq Bt C Ad κ ϑ cX hBq hBt hC hAd hκ hκ1 hϑ hϑ1 hcX
  -- cz, Cz, x1 from ZBody at δ = 1/6, C0 = 2, before Cflat0
  obtain ⟨cz, Cz, x1, hcz, hZAt⟩ := hZ (1 / 6) 2 (by norm_num) (by norm_num)
  -- As and A chosen from Ad, C, Bt only, before Cflat0
  obtain ⟨As, hAs_def⟩ : ∃ As : ℝ, As = Ad + C + 2 + Bt / 2 := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = Ad + C + 3 / 2 := ⟨_, rfl⟩
  have hAs : 0 < As := by rw [hAs_def]; linarith
  have hA : 0 < A := by rw [hA_def]; linarith
  refine ⟨max 1 (6 * (2 * As + 2) / cz), ?_⟩
  intro Cflat hCflat
  have hC1 : 1 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  have hC2 : 6 * (2 * As + 2) / cz ≤ Cflat := le_trans (le_max_right _ _) hCflat
  obtain ⟨K1, x01, hK1, hx01, hS⟩ := hSmall As Bt C cX hAs hBt hC hcX
  obtain ⟨K2, x02, hK2, hx02, hP⟩ :=
    hSparse cz Cz x1 hcz hZAt As A Bq Bt C κ ϑ cX hAs hA hBq hBt hC hκ hκ1 hϑ hϑ1 hcX Cflat hC1 hC2
  refine ⟨K1 + K2, max x01 x02, ?_⟩
  intro x hx M N P u q s0 χm χk Pset w α β hq1 hqB hs01 hs0q hM hN hMN hP1 hP2 hPset hw hα hβ1 hβ2
  have hx1 : x01 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x02 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  obtain ⟨hαs, hαb⟩ := hAdm x κ M α hMpos hα
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hR : 0 ≤ M * N * Real.log x ^ Bt := by
    have := Real.rpow_nonneg hlog Bt
    positivity
  rw [hBand (M * N * Real.log x ^ Bt) (Real.log x ^ (-As)) M N P u q s0 χm χk Pset w α β hR]
  have h1 := hS x hx1 M N P u q s0 χm χk Pset w α β hs01 hM hN hMN hαs hαb hβ1 hβ2
  have h2 := hP x hx2 M N P u q s0 χm χk Pset w α β hq1 hqB hs01 hs0q hM hN hMN hP1 hP2 hPset hw hα
    hβ1 hβ2
  have e1 : (-2 : ℝ) * As + 2 * C + 4 + Bt = -(2 * Ad) := by rw [hAs_def]; ring
  have e2 : (3 : ℝ) - 2 * A + 2 * C = -(2 * Ad) := by rw [hA_def]; ring
  rw [e1] at h1
  rw [e2] at h2
  have hs0 : (1 : ℝ) ≤ s0 := by exact_mod_cast hs01
  have hL : 0 ≤ Real.log x ^ (-(2 * Ad)) := Real.rpow_nonneg hlog _
  -- s0^(-2) ≤ s0^(-1)
  have h3 : K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) ^ 2 ≤ K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg hK2 hL) (by linarith) (by nlinarith)
  calc _ ≤ K1 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) + K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) ^ 2 :=
        add_le_add h1 h2
    _ ≤ K1 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) + K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) := by linarith
    _ = (K1 + K2) * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) := by ring

end Audit770FromParts
