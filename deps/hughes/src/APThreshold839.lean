import MajFoldPlan

namespace ArcPointGate839.Threshold
open ArcsFold.ArcsMJ ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd Filter

theorem power_le_exp_eventually (a δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ Real.exp (L ^ δ) := by
  have h := ((isLittleO_log_rpow_atTop hδ).const_mul_left a).eventuallyLE
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with L h hL
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  calc
    Real.log L * a ≤ |a * Real.log L| := by simpa [mul_comm] using le_abs_self (a * Real.log L)
    _ ≤ L ^ δ := by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le δ)] using h

theorem thresholds (A0 κ : ℝ) (hκ : κ < 1) (ν : ℤ) :
    ∃ x0 : ℝ, Real.exp 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      2 ≤ Real.log x ∧ |(ν : ℝ)| ≤ Real.log x ∧
      Real.log x ^ (A0 + 1) ≤ Real.exp (Real.log x ^ (1 - κ)) := by
  have h := Real.tendsto_log_atTop.eventually (power_le_exp_eventually (A0 + 1) (1 - κ) (by linarith))
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 |(ν : ℝ)|))
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and hL)
  refine ⟨max (Real.exp 1) a, le_max_left _ _, fun x hx => ?_⟩
  have hs := ha x ((le_max_right _ _).trans hx)
  exact ⟨(le_max_left _ _).trans hs.2, (le_max_right _ _).trans hs.2, hs.1⟩

theorem arc_scales (L A0 Cflat : ℝ) (ν : ℤ) (q : ℕ) (lam : ℝ)
    (hL : 2 ≤ L) (hν : |(ν : ℝ)| ≤ L) (hC : A0 + 2 ≤ Cflat)
    (hq : (q : ℝ) ≤ |(ν : ℝ)| * L ^ A0)
    (hlam : |lam| ≤ 2 * L ^ A0) (hμ : |(ν : ℝ) * lam| ≤ 2 * L ^ A0) :
    (q : ℝ) ≤ L ^ (A0 + 1) ∧ |lam| ≤ L ^ (A0 + 1) ∧
      |(ν : ℝ) * lam| ≤ L ^ (A0 + 1) ∧
      |-(ν : ℝ) * lam| ≤ L ^ (A0 + 1) ∧ (q : ℝ) < L ^ Cflat := by
  have hLp : 0 < L := by linarith
  have hadd : L ^ (A0 + 1) = L ^ A0 * L := by rw [Real.rpow_add hLp, Real.rpow_one]
  have htwo : 2 * L ^ A0 ≤ L ^ (A0 + 1) := by
    rw [hadd]
    nlinarith [Real.rpow_pos_of_pos hLp A0]
  have hq' : (q : ℝ) ≤ L ^ (A0 + 1) := by
    rw [hadd]
    exact hq.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hν (Real.rpow_nonneg hLp.le A0))
  refine ⟨hq', hlam.trans htwo, hμ.trans htwo, ?_, ?_⟩
  · simpa only [neg_mul, abs_neg] using hμ.trans htwo
  · exact hq'.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith))

theorem band_prime_above_q (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ Cflat cY L : ℝ) (X : Data) (hX : X.K = K0) (k : Kern)
    (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (hL : 0 < L)
    (q : ℕ) (hq : (q : ℝ) < L ^ Cflat) (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
    (q : ℝ) < p := by
  have hband := congrArg (fun S : Finset ℕ => p ∈ S) (hb.1 i)
  have hp' : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  have hp'' : p ∈ (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := hband.mp hp'
  have hlow : L ^ Cflat ≤ Real.exp (X.w i) := by
    rw [Real.rpow_def_of_pos hL]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hb.2.2.1 i)
  exact (hq.trans_le hlow).trans (Finset.mem_filter.mp hp'').2.2

end ArcPointGate839.Threshold
