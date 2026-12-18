import ScaleBase510

namespace ScaleFactsProof510
open Reg Count Dirty Engine EngineRoot RootEdge487 ScaleBase510

/-- The frozen scale conclusion already holds at log x ≥ 1. -/
theorem scaleFacts : RootEdge487.ScaleFacts := by
  classical
  intro F hF
  have hc : 0 ≤ F.c := by linarith [hF.2.1]
  have hκ : 0 < F.κ := hF.2.2.1
  have hθ : 0 < F.θ := hF.2.2.2.1
  have hcθ : 0 < F.cθ := hF.2.2.2.2.2.2.2.2.1
  have hflat : 0 ≤ F.Cflat := by
    have hbound := hF.2.2.2.2.2.2.1
    have hK : (0:ℝ) ≤ F.K0 := Nat.cast_nonneg _
    have hm : 0 ≤ 30 * F.κ * (F.K0:ℝ) := by positivity
    linarith
  refine ⟨max 2 (Real.exp 1), le_max_left _ _, ?_⟩
  intro x hx X hX k A B hat
  have hxp : 0 < x := by have := le_trans (le_max_left _ _) hx; linarith
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxp).mpr
    (le_trans (le_max_right _ _) hx)
  let L := Real.log x
  have hLp : 0 < L := by dsimp [L]; linarith
  have hL0 : 0 ≤ L := hLp.le
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hb := hat.1.1
  have hJ : (X.J:ℝ) ≤ L ^ F.κ := hb.2.2.2.1
  have hY : 1 ≤ k.Y := hb.2.2.2.2.1
  have hcap : ∀ i : Fin X.K, F.c * X.w i ≤ L ^ F.θ := hat.1.2.1
  have hYlog : Real.log k.Y ≤ F.cθ * L ^ F.θ := hat.1.2.2.1
  have hw : ∀ i : Fin X.K, 0 ≤ X.w i := by
    intro i
    exact le_trans (mul_nonneg hflat hlogL) (hb.2.2.1 i)
  have ha : ∀ i : Fin X.K, 0 ≤ F.c * X.w i := fun i => mul_nonneg hc (hw i)
  have hH0 : 0 ≤ H X F.c := Finset.sum_nonneg (fun i hi => ha i)
  have hstep : ∀ i j : Fin X.K, (i:ℕ)+1 = (j:ℕ) →
      16 * (F.c * X.w i) ≤ F.c * X.w j := by
    intro i j hij
    calc 16 * (F.c * X.w i) ≤ (8 * F.c) * (F.c * X.w i) :=
          mul_le_mul_of_nonneg_right (by linarith [hF.2.1]) (ha i)
      _ = F.c * (8 * F.c * X.w i) := by ring
      _ ≤ F.c * X.w j := mul_le_mul_of_nonneg_left (hb.2.1 i j hij) hc
  have hH : H X F.c ≤ alpha * L ^ F.θ := by
    exact geometric_cap X.K (fun i => F.c * X.w i) (L ^ F.θ)
      (Real.rpow_nonneg hL0 _) ha hstep hcap
  have hLK : 1 ≤ L ^ F.κ := Real.one_le_rpow hL1 hκ.le
  refine ⟨hL1, by linarith, hH0, hH, ?_, ?_⟩
  · intro i
    exact ratio_cap X F.K0 F.hK0 hX F.c F.κ F.Cflat F.cY L k hb i
  · intro hactive
    obtain ⟨G, D, hG, hD, hdlo, hdhi⟩ :
        ∃ (G : Finset (Site X)) (D : ℕ), IsG (setup X) G ∧ IsOmission X G D ∧
          k.d0 ≤ (D:ℝ) ∧ (D:ℝ) < 2 * k.d0 := by
      by_contra hn
      exact hactive (fun G hG D hD hwin => hn ⟨G, D, hG, hD, hwin⟩)
    have ho := omission_bound X G D F.c hG hD (fun q =>
      band_cap X F.K0 F.hK0 hX F.c F.κ F.Cflat F.cY L k hb q.1 (val q) q.2.2)
    have hD1 : (1:ℝ) ≤ D := by exact_mod_cast ho.1
    have hdhalf : 1/2 < k.d0 := by linarith
    have hdp : 0 < k.d0 := by linarith
    have hdup : k.d0 ≤ Real.exp ((X.J:ℝ) * H X F.c) := le_trans hdlo ho.2
    have hU : 0 ≤ U F := le_max_right _ _
    have hv : 0 ≤ v F := abs_nonneg _
    have hcp32 : 32 ≤ cp F := by
      have hm : 0 ≤ 16384 * v F * U F := by positivity
      unfold cp
      linarith
    have hcpp : 0 < cp F := by linarith
    have hsize : 1 ≤ size F k := by
      unfold size
      have hd16 : 16 < cp F * k.d0 := by nlinarith
      have hs : cp F * k.d0 ≤ cp F * k.d0 * k.Y :=
        le_mul_of_one_le_right (by positivity) hY
      linarith
    have hsizep : 0 < size F k := by linarith
    have hlogd : Real.log k.d0 ≤ (X.J:ℝ) * H X F.c :=
      (Real.log_le_iff_le_exp hdp).mpr hdup
    have hu : 0 ≤ u F := by unfold u; linarith
    have hLu : 1 ≤ L ^ u F := Real.one_le_rpow hL1 hu
    have hpow : L ^ F.κ * L ^ F.θ = L ^ u F := by
      rw [← Real.rpow_add hLp]
      congr 1
      unfold u
      ring
    have hJH : (X.J:ℝ) * H X F.c ≤ alpha * L ^ u F := by
      calc (X.J:ℝ) * H X F.c ≤ L ^ F.κ * (alpha * L ^ F.θ) :=
            mul_le_mul hJ hH hH0 (Real.rpow_nonneg hL0 _)
        _ = alpha * L ^ u F := by rw [← mul_assoc, mul_comm _ alpha, mul_assoc, hpow]
    have hcpLog : 0 ≤ Real.log (cp F) := Real.log_nonneg (by linarith)
    have hlogcp : Real.log (cp F) ≤ Real.log (cp F) * L ^ u F :=
      le_mul_of_one_le_right hcpLog hLu
    have htheta : L ^ F.θ ≤ L ^ u F :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by unfold u; linarith)
    have hlogY : Real.log k.Y ≤ F.cθ * L ^ u F :=
      le_trans hYlog (mul_le_mul_of_nonneg_left htheta hcθ.le)
    refine ⟨hdhalf, hdup, hsize, ?_⟩
    have helog : Real.log (size F k) = Real.log (cp F) + Real.log k.d0 + Real.log k.Y := by
      unfold size
      rw [Real.log_mul (mul_pos hcpp hdp).ne' (by linarith : k.Y ≠ 0),
        Real.log_mul hcpp.ne' hdp.ne']
    rw [helog]
    unfold CT
    nlinarith

end ScaleFactsProof510
