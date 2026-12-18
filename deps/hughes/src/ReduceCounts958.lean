import ReduceCore958
import ReduceDecay958

namespace ReduceCounts958
open CofPlan ReduceProbe951 ReduceCore958 ReduceDecay958 Finset Real Filter

theorem exceptional_count (hp : CofPlan.PrimeBounds) (κ D : ℝ)
    (hk : 0 < κ) (hk1 : κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      (((smoothBad ⌊2 * x⌋₊ (exp (log x ^ (1 - κ))) (x ^ (1 / 100 : ℝ))).card +
        (roughBad ⌊2 * x⌋₊ (exp (log x ^ (1 - κ)))).card : ℕ) : ℝ) ≤
        C * x * log x ^ (-D) := by
  obtain ⟨Cp, hCp⟩ := hp.2.2
  let Cpr := max 1 Cp
  have hCpr : 0 < Cpr := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨2 * Cpr + 4, by positivity, ?_⟩
  have hs := Real.tendsto_log_atTop.eventually
    (eventual_exp_rpow_le κ (1 / 100) (D + 1) hk (by norm_num))
  have hr := Real.tendsto_log_atTop.eventually
    (eventual_exp_rpow_le (1 - κ) 1 D (by linarith) (by norm_num))
  have hz := ((tendsto_rpow_atTop (show 0 < 1 - κ by linarith)).comp
    Real.tendsto_log_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  have hl := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hs, hr, hz, hl, eventually_ge_atTop (2 : ℝ)] with x hs hr hz hl hx
  let Z := exp (log x ^ (1 - κ))
  let E := x ^ (1 / 100 : ℝ)
  let M := ⌊2 * x⌋₊
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := by linarith
  have hZ : exp 4 ≤ Z := Real.exp_le_exp.mpr hz
  have hZ0 : 0 < Z := exp_pos _
  have hE0 : 0 < E := Real.rpow_pos_of_pos hx0 _
  have hM : (M : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hprod : shiftedProduct Z ≤ Cpr * log x := by
    have h := hCp Z hZ
    change shiftedProduct Z ≤ _
    have hn : shiftedProduct Z ≤ Cp * log Z := by
      simpa only [shiftedProduct, Nat.primesLE_eq_filter_Icc_one] using h
    have hlog : log Z = log x ^ (1 - κ) := log_exp _
    rw [hlog] at hn
    apply hn.trans
    apply mul_le_mul (le_max_right 1 Cp)
      (by simpa using Real.rpow_le_rpow_of_exponent_le hl (show 1 - κ ≤ 1 by linarith))
      (Real.rpow_nonneg hL.le _) hCpr.le
  have hE : E ^ (-(1 / log Z)) ≤ log x ^ (-(D + 1)) := by
    rw [show E ^ (-(1 / log Z)) = exp (-(1 / 100 : ℝ) * log x ^ κ) from
      smooth_power x κ (by linarith)]
    exact hs
  have hpow : log x ^ (-(D + 1)) * log x = log x ^ (-D) := by
    calc
      _ = log x ^ (-(D + 1)) * log x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = log x ^ (-(D + 1) + 1) := (Real.rpow_add hL _ _).symm
      _ = log x ^ (-D) := by congr 1; ring
  have hsm : ((smoothBad M Z E).card : ℝ) ≤ (2 * Cpr) * x * log x ^ (-D) := by
    calc
      _ ≤ (M : ℝ) * E ^ (-(1 / log Z)) * shiftedProduct Z := rankin_raw M Z E hZ hE0
      _ ≤ ((M : ℝ) * E ^ (-(1 / log Z))) * (Cpr * log x) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ ((2 * x) * log x ^ (-(D + 1))) * (Cpr * log x) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hM hE (Real.rpow_nonneg hE0.le _) (by positivity)) (by positivity)
      _ = (2 * Cpr) * x * (log x ^ (-(D + 1)) * log x) := by ring
      _ = (2 * Cpr) * x * log x ^ (-D) := by rw [hpow]
  have hrough : ((roughBad M Z).card : ℝ) ≤ 4 * x * log x ^ (-D) := by
    calc
      _ ≤ 2 * (M : ℝ) / Z := rough_nonsquarefree_count_pos M Z hZ0
      _ ≤ 4 * x / Z := div_le_div_of_nonneg_right (by linarith) hZ0.le
      _ = 4 * x * exp (-(log x ^ (1 - κ))) := by simp only [Z, div_eq_mul_inv, Real.exp_neg]
      _ ≤ 4 * x * log x ^ (-D) := mul_le_mul_of_nonneg_left (by simpa using hr) (by positivity)
  change (((smoothBad M Z E).card + (roughBad M Z).card : ℕ) : ℝ) ≤ _
  push_cast
  dsimp [M, Z, E] at hsm hrough ⊢
  nlinarith

end ReduceCounts958
