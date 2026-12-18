import Cof2Plan

namespace PrimePower1087
open Filter

lemma rpow_budget (t K : ℝ) (ht : t < 1) :
    ∀ᶠ L : ℝ in atTop, K * L ^ t ≤ L / 4 := by
  have hh := (tendsto_rpow_atTop (by linarith : 0 < 1-t)).eventually
    (eventually_ge_atTop (4*K))
  filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with L hlarge hL
  have hm := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hL.le t)
  rw [← Real.rpow_add hL, show (1-t)+t=1 by ring, Real.rpow_one] at hm
  nlinarith

lemma analytic_budget (κ θ A K : ℝ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (L ^ (1-κ)) * (2*L) * Real.exp (K * L ^ θ) ≤
        2 * Real.exp L * L ^ (-A) := by
  have hpoly := (isLittleO_rpow_exp_pos_mul_atTop (A+1)
    (b := (1/2 : ℝ)) (by norm_num)).eventuallyLE
  filter_upwards [rpow_budget (1-κ) 1 (by linarith), rpow_budget θ K hθ,
    hpoly, eventually_gt_atTop (0 : ℝ)] with L hZ hK hpoly hL
  have hpoly' : L ^ (A+1) ≤ Real.exp ((1/2 : ℝ)*L) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le (A+1)),
      abs_of_pos (Real.exp_pos _)] using hpoly
  have hsum : L ^ (1-κ) + K * L ^ θ ≤ L/2 := by linarith
  have hpower : L ^ (-A) * L ^ (A+1) = L := by
    rw [← Real.rpow_add hL, show -A+(A+1)=1 by ring, Real.rpow_one]
  have hexp : Real.exp (L/2) * L ≤ Real.exp L * L ^ (-A) := by
    have hm := mul_le_mul_of_nonneg_left hpoly' (show 0 ≤ Real.exp (L/2)*L^(-A) by positivity)
    calc Real.exp (L/2) * L = (Real.exp (L/2)*L^(-A)) * L^(A+1) := by rw [mul_assoc, hpower]
      _ ≤ (Real.exp (L/2)*L^(-A)) * Real.exp ((1/2 : ℝ)*L) := hm
      _ = Real.exp L * L^(-A) := by
        calc (Real.exp (L/2)*L^(-A)) * Real.exp ((1/2 : ℝ)*L)
            = (Real.exp (L/2) * Real.exp ((1/2 : ℝ)*L)) * L^(-A) := by ring
          _ = Real.exp L * L^(-A) := by rw [← Real.exp_add]; congr 2; ring
  calc Real.exp (L ^ (1-κ)) * (2*L) * Real.exp (K * L ^ θ)
      = 2 * (Real.exp (L ^ (1-κ) + K * L ^ θ) * L) := by rw [Real.exp_add]; ring
    _ ≤ 2 * (Real.exp (L/2) * L) := by gcongr
    _ ≤ 2 * (Real.exp L * L^(-A)) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = _ := by ring

lemma eventual_bound (κ θ A K : ℝ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      Rough.Zc x κ * Real.log (2*x) * Real.exp (K * Real.log x ^ θ) ≤
        2 * x * Real.log x ^ (-A) := by
  have hh := Real.tendsto_log_atTop.eventually (analytic_budget κ θ A K hκ hθ)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hh
  refine ⟨max 2 x0, le_max_left _ _, ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0' : x0 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlog : Real.log (2*x) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hxpos.ne']
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hx2
    linarith
  calc Rough.Zc x κ * Real.log (2*x) * Real.exp (K * Real.log x ^ θ)
      ≤ Real.exp (Real.log x ^ (1-κ)) * (2*Real.log x) * Real.exp (K*Real.log x^θ) := by
        unfold Rough.Zc
        gcongr
    _ ≤ 2 * Real.exp (Real.log x) * Real.log x ^ (-A) := hx0 x hx0'
    _ = _ := by rw [Real.exp_log hxpos]

end PrimePower1087
