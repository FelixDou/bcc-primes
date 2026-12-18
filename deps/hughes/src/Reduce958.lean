import ReduceFinite958
import ReduceCounts958
import CofBridgeDefs

namespace Reduce958
open CofPlan ReduceCore958 ReduceProbe951 ReduceCounts958 Finset Real Filter

theorem sig_norm (ξ : ℕ → ℂ) (hξ : ∀ n, ‖ξ n‖ ≤ 1) (n : ℕ) :
    ‖EngineEnd.sig ξ n‖ ≤ 1 := by
  simp only [EngineEnd.sig, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

theorem reduce (hPrime : CofPlan.PrimeBounds) (hFb : CofPlan.FbTau)
    (hMoment : CofPlan.TauMoment) (hBands : CofBridge.BandsOf) : CofPlan.Reduce := by
  intro c κ θ A fa hc hk hθ hrange hA hfa Cflat hCflat ν hν
  obtain ⟨Cc, hCc, hcount⟩ := exceptional_count hPrime κ (2 * A + 3) hk (by linarith)
  obtain ⟨Cm0, xm, hm⟩ := hMoment fa ν hfa
  let Cm := max 1 Cm0
  have hCm : 0 < Cm := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.sqrt (Cc * Cm), ?_⟩
  apply Filter.eventually_atTop.mp
  have hlog := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ))
  filter_upwards [hcount, hlog, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop xm,
      eventually_ge_atTop (|(ν : ℝ)| + 2)] with x hcount hlog hx hxm hxν
  intro X ξ γ g g0 hband hξ hγ hMob
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := by linarith
  have hdis := (hBands c θ Cflat x hc hCflat hlog X
    hband.1 hband.2.1 hband.2.2.1 hband.2.2.2).2.1
  have hsig : ∀ n, ‖EngineEnd.sig ξ n‖ ≤ 1 := sig_norm ξ hξ
  have hpos : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 1 ≤ ReduceCore958.affineNat fa ν n := by
    intro n hn
    have hnR : x < (n : ℝ) := (Nat.floor_lt hx0.le).mp (mem_Ioc.mp hn).1
    have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
    have hmul := mul_le_mul_of_nonneg_right hfaR (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hv := neg_abs_le (ν : ℝ)
    have hR : (0 : ℝ) < (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by nlinarith
    have hI : (0 : ℤ) < (fa : ℤ) * (n : ℤ) + ν := by exact_mod_cast hR
    exact Int.pos_iff_toNat_pos.mp hI
  have hfin := ReduceCore958.reduce_finite hFb x κ fa ν X (EngineEnd.sig ξ) γ g g0
    hdis hsig hγ hMob hpos
  have hm' : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
      ((ReduceCore958.affineNat fa ν n).divisors.card : ℝ) ^ 2) ≤ Cm * x * log x ^ (3 : ℝ) := by
    apply (hm x hxm).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 Cm0) hx0.le) (Real.rpow_nonneg hL.le _)
  let err := Sfa X ξ γ fa ν x g - Sfa X ξ γ fa ν x (c1 x κ g0)
  change ‖err‖ ^ 2 ≤ _ at hfin
  have hpow : log x ^ (-(2 * A + 3)) * log x ^ (3 : ℝ) = log x ^ (-2 * A) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hhalf : (log x ^ (-A)) ^ 2 = log x ^ (-2 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    norm_num
    ring
  have hsq : ‖err‖ ^ 2 ≤ (Real.sqrt (Cc * Cm) * x * log x ^ (-A)) ^ 2 := by
    calc
      ‖err‖ ^ 2 ≤ _ := hfin
      _ ≤ (Cc * x * log x ^ (-(2 * A + 3))) * (Cm * x * log x ^ (3 : ℝ)) :=
        mul_le_mul hcount hm' (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      _ = Cc * Cm * x ^ 2 * (log x ^ (-(2 * A + 3)) * log x ^ (3 : ℝ)) := by ring
      _ = Cc * Cm * x ^ 2 * log x ^ (-2 * A) := by rw [hpow]
      _ = (Real.sqrt (Cc * Cm) * x * log x ^ (-A)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hCc.le hCm.le), hhalf]
  have hnonneg : 0 ≤ Real.sqrt (Cc * Cm) * x * log x ^ (-A) := by positivity
  nlinarith [norm_nonneg err]

end Reduce958
