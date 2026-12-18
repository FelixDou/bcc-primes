import FoldAssemblyHelpers810

open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV

namespace FoldAssembly810

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem assembly : ArcsFold.ArcsMJ.ArcL2BAssembly := by
  classical
  intro hG hFactor hPieces hAL
  intro K0 hK0 c κ θ Bq Bt Bm C Ad cY cX v0 η hη hηs hc hκ hκ1 hθ hθ1
    hBq hBt hBm hC hAd hcY hcX hv0
  obtain ⟨Cg, hCg, hG⟩ := hG η hη hηs
  let Ad' := Ad + θ + 2 * Bm
  have hAd' : 0 < Ad' := by dsimp [Ad']; positivity
  obtain ⟨CF0, hAL⟩ := hAL Bq Bt C Ad' κ θ cX hBq hBt hC hAd' hκ hκ1 hθ hθ1 hcX
  refine ⟨max 1 CF0, ?_⟩
  intro Cflat hCF
  have hCF1 : 1 ≤ Cflat := (le_max_left _ _).trans hCF
  obtain ⟨Ka, xa, hAL⟩ := hAL Cflat ((le_max_right _ _).trans hCF)
  let Kp := max Ka 1
  refine ⟨64 * Cg ^ 2 * Kp / v0 ^ 2, max xa (Real.exp (Real.exp 1)), ?_⟩
  intro x hx X hX k M N μ q s0 χm χk ρ α β hBH hw hV hq hqL hs0 hs0q hM hN hMN hμ hρ hα hβ hβb
  let L := Real.log x
  have hxbase : Real.exp (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxbase
  have hL : Real.exp 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos _) hxbase
  have hL1 : 1 ≤ L := (le_of_lt (Real.one_lt_exp_iff.mpr (by norm_num))).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL1
  have hMp : 0 < M := (Real.rpow_pos_of_pos hx0 _).trans_le hM
  have hNp : 0 < N := (Real.rpow_pos_of_pos hx0 _).trans_le hN
  let T := M * N * L ^ Bt
  have hT : 0 < T := by dsimp [T]; positivity
  let ν : Measure ℝ := volume.restrict (Set.Icc (-T) T)
  let W : ℝ → ℝ := fun t => ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
  have hW0 : ∀ t, 0 ≤ W t := fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWc : Continuous W := by
    have hm : Continuous (Mal M q s0 χm α) := continuous_const.mul (dpoly_continuous _ _)
    have hn : Continuous (Nbe N q χk β) := continuous_const.mul (dpoly_continuous _ _)
    exact (hm.norm.pow 2).mul (hn.norm.pow 2)
  have hWi : Integrable W ν := hWc.continuousOn.integrableOn_Icc
  have hKp : 0 < Kp := lt_of_lt_of_le (by norm_num) (le_max_right Ka 1)
  let R := Kp * L ^ (-(2 * Ad')) / (s0 : ℝ)
  have hs0p : 0 < (s0 : ℝ) := by exact_mod_cast hs0
  have hRp : 0 < R := by dsimp [R]; positivity
  let i0 : Fin X.K := ⟨0, by omega⟩
  obtain ⟨gh, hghform, hghi, hghbound, hInv⟩ := hG μ
  obtain ⟨hS, hFactor⟩ := hFactor K0 hK0 c κ Cflat cY L X hX k hc
    (by linarith) hL1 hBH η μ ρ gh hρ hghi hInv
  change ∀ i t, ‖bandS X ρ i t‖ ≤ 1 at hS
  let pv : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp (X.w i0)
  let ps : ℕ → Finset ℕ := fun n => (P X i0).filter
    (fun p : ℕ => pv n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * pv n)
  let wt : ℕ → ℕ → ℂ := fun n p => if pv n ≤ (p : ℝ) then ρ p * (pv n : ℂ) / (p : ℂ) else 0
  obtain ⟨J, hcard, hcover, hdis, hdata, hsum⟩ :=
    hPieces K0 hK0 c κ Cflat cY L θ X hX k hc hCF1 hL hBH hw ρ hρ i0
  have hpiece : ∀ u n, n ∈ J → (∫ t, ‖Ps (pv n) (ps n) (wt n) (t + u)‖ ^ 2 * W t ∂ν) ≤ R := by
    intro u n hn
    rcases hdata n hn with ⟨hp, hplo, hplog, hplogL, hps, hwt, hwtval⟩
    have ht := hAL x ((le_max_left _ _).trans hx) M N (pv n) u q s0 χm χk (ps n) (wt n) α β
      hq hqL hs0 hs0q hM hN hMN hplo hplogL hps hwt hα hβ hβb
    rw [intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T), ← integral_Icc_eq_integral_Ioc] at ht
    have hKa : Ka ≤ Kp := le_max_left _ _
    have hreplace : Ka * L ^ (-(2 * Ad')) / (s0 : ℝ) ≤ R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKa (Real.rpow_pos_of_pos hL0 _).le) hs0p.le
    apply le_trans ?_ hreplace
    simpa only [ν, W, mul_assoc] using ht
  have hpiecei : ∀ u n, n ∈ J → Integrable (fun t => ‖Ps (pv n) (ps n) (wt n) (t + u)‖ ^ 2 * W t) ν := by
    intro u n hn
    have hp : Continuous (Ps (pv n) (ps n) (wt n)) :=
      ps_continuous _ _ _ (fun p hp => ((hdata n hn).2.2.2.2.1 p hp).1)
    exact (((hp.comp (continuous_id.add continuous_const)).norm.pow 2).mul hWc).continuousOn.integrableOn_Icc
  have hY : 0 < k.Y := lt_of_lt_of_le (by norm_num) hBH.2.2.2.2.1
  let f : ℝ → ℝ → ℂ := fun u t => (k.Y : ℂ) ^ (-((u : ℂ) * I)) * ∏ i, bandS X ρ i (t + u)
  have hfc : Continuous (Function.uncurry f) := by
    have hy : Continuous (fun u : ℝ => (k.Y : ℂ) ^ (-((u : ℂ) * I))) := by
      simpa only [Function.comp_def, Complex.ofReal_neg, neg_mul] using
        (phase_continuous hY).comp continuous_neg
    exact (hy.comp continuous_fst).mul (continuous_finset_prod _ (fun i _ =>
      (bandS_continuous X ρ i).comp (continuous_snd.add continuous_fst)))
  have hf1 : ∀ u t, ‖f u t‖ ≤ ‖bandS X ρ i0 (t + u)‖ := by
    intro u t
    have hnY : ‖(k.Y : ℂ) ^ (-((u : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
      simp
    dsimp [f]
    rw [norm_mul, hnY, one_mul]
    exact norm_prod_le_factor _ (fun i => hS i (t + u)) i0
  have hfb : ∀ u t, ‖f u t‖ ≤ 1 := fun u t => (hf1 u t).trans (hS _ _)
  have hslice : ∀ u, (∫ t, ‖f u t‖ ^ 2 * W t ∂ν) ≤ v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R := by
    intro u
    have hi : Integrable (fun t => ‖bandS X ρ i0 (t + u)‖ ^ 2 * W t) ν :=
      ((((bandS_continuous X ρ i0).comp (continuous_id.add continuous_const)).norm.pow 2).mul hWc).continuousOn.integrableOn_Icc
    calc
      _ ≤ ∫ t, ‖bandS X ρ i0 (t + u)‖ ^ 2 * W t ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW0 t))) hi
          (Filter.Eventually.of_forall (fun t => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hf1 u t) 2) (hW0 t)))
      _ ≤ _ := piece_integral_bound hv0 (hV i0) hsum hW0 u (hpiecei u) (hpiece u)
  have hmix := FoldMixing810.mixing_bound hghi hfc hfb hWi hW0 hslice
  have htarget : (∫ t in (-T)..T, ‖ArcsFold.ArcsMJ.Bl X k.Y η μ ρ t‖ ^ 2 *
      ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
      (∫ u, ‖gh u‖) ^ 2 * (v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R) := by
    rw [intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    convert hmix using 1
    congr 1
    funext t
    rw [(hFactor t).2]
    simp only [f, bandS, W, mul_assoc]
  have hLbm : 1 ≤ L ^ Bm := Real.one_le_rpow hL1 hBm.le
  have hH : (∫ u, ‖gh u‖) ≤ 4 * Cg * (L ^ Bm) ^ 2 := by
    have hs : (1 + |μ|) ^ 2 ≤ 4 * (L ^ Bm) ^ 2 := by nlinarith only [abs_nonneg μ, hμ, hLbm]
    exact hghbound.trans (by nlinarith only [mul_le_mul_of_nonneg_left hs hCg.le])
  have hH0 : 0 ≤ ∫ u, ‖gh u‖ := integral_nonneg (fun u => norm_nonneg _)
  have hHsq := pow_le_pow_left₀ hH0 hH 2
  have hcardsq := pow_le_pow_left₀ (Nat.cast_nonneg J.card) hcard 2
  have hnum : (∫ u, ‖gh u‖) ^ 2 * (v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R) ≤
      (4 * Cg * (L ^ Bm) ^ 2) ^ 2 * (v0⁻¹ ^ 2 * (2 * L ^ θ) ^ 2 * R) := by
    apply mul_le_mul hHsq
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardsq (sq_nonneg _)) hRp.le
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hRp.le
    · exact sq_nonneg _
  apply htarget.trans (hnum.trans_eq ?_)
  have hpows : (L ^ Bm) ^ (4 : ℕ) * (L ^ θ) ^ (2 : ℕ) * L ^ (-(2 * Ad')) = L ^ (-(2 * Ad)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    dsimp [Ad']
    ring
  dsimp [R]
  calc
    _ = (64 * Cg ^ 2 * Kp / v0 ^ 2) *
        ((L ^ Bm) ^ (4 : ℕ) * (L ^ θ) ^ (2 : ℕ) * L ^ (-(2 * Ad'))) / (s0 : ℝ) := by ring
    _ = _ := by rw [hpows]


end FoldAssembly810
