import RoughRootTools928
import RoughPins

open Filter Finset
open scoped Topology

namespace RoughRoot928

theorem main (hD : RoughPlan.AsmD) (hE : RoughPlan.AsmE)
    (hm : RoughPlan.MuOverN) (hl : RoughPlan.MuLogOverN)
    (hp : RoughPins.VPtoPNT) : Rough.Main := by
  intro hVP κ cA hκ hκhalf hcA
  have hP : ArcsMS.MuPNT := hp hVP
  obtain ⟨K, hK, hbase⟩ := assembly hD hE hP κ cA hκ (by linarith) hcA
  obtain ⟨cm, Cm, hcm, hmrate⟩ := hm.1 hVP
  obtain ⟨cl, Cl, hcl, hlrate⟩ := hl.1 hVP
  let c := min cm cl
  let B := |Cm| + |Cl|
  let P := B + 1
  have hc : 0 < c := lt_min hcm hcl
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBm : Cm ≤ B := (le_abs_self Cm).trans (by dsimp [B]; linarith [abs_nonneg Cl])
  have hBl : Cl ≤ B := (le_abs_self Cl).trans (by dsimp [B]; linarith [abs_nonneg Cm])
  have hP1 : 1 ≤ P := by dsimp [P]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hC : K ≤ K * P := by nlinarith
  have ht := Real.tendsto_log_atTop.eventually (vp_le_exp_eventual κ c hκhalf hc)
  have hout : ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x →
      |Rough.Dsum x κ N| ≤ (K * P) * Real.log x * Real.exp (-(Real.log x ^ κ) / 50) ∧
      |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
        (K * P) * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
          (K * P) * Real.log x ^ (2 : ℝ) * Real.exp (-(Real.log x ^ κ) / 50) := by
    filter_upwards [hbase, ht] with x hb hrate
    intro N hN hNx
    have hx := hb.1
    have hL := hb.2.1
    have hL0 : 0 ≤ Real.log x := by linarith
    have hW := hb.2.2.1
    let ε := B * Real.exp (-c * Real.sqrt (Real.log x / 10))
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    have hr : ∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
        |∑ n ∈ Icc 1 ⌊t⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε := by
      intro t ht
      have ht2 : 2 ≤ t := hW.trans ht
      have hm0 := hmrate t ht2
      have hl0 := hlrate t ht2
      have hm1 := vp_monotone hx ht hc.le (show c ≤ cm from min_le_left _ _)
      have hl1 := vp_monotone hx ht hc.le (show c ≤ cl from min_le_right _ _)
      constructor
      · exact hm0.trans ((mul_le_mul_of_nonneg_right hBm (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hm1 hB))
      · exact hl0.trans ((mul_le_mul_of_nonneg_right hBl (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hl1 hB))
    obtain ⟨hd, he⟩ := hb.2.2.2 N hN hNx ε hε hr
    have htail := tail_le_exp (Real.log x) κ hL0
    have hs : ε + Real.exp (-(Real.log x ^ κ) / 20) ≤
        P * Real.exp (-(Real.log x ^ κ) / 50) := by
      dsimp [ε, P]
      nlinarith [mul_le_mul_of_nonneg_left hrate hB]
    have hd1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hK0 hL0)
    have he1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hK0 (sq_nonneg (Real.log x)))
    have hQ : 0 ≤ Real.log x / Rough.Zc x κ := div_nonneg hL0 (Real.exp_pos _).le
    constructor
    · apply hd.trans
      calc
        _ ≤ K * Real.log x * (P * Real.exp (-(Real.log x ^ κ) / 50)) := hd1
        _ = _ := by ring
    · apply he.trans
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hQ) (cZ_nonneg _)
      · calc
          _ ≤ K * Real.log x ^ 2 * (P * Real.exp (-(Real.log x ^ κ) / 50)) := he1
          _ = _ := by rw [Real.rpow_two]; ring
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hout
  exact ⟨K * P, x0, hx0⟩


end RoughRoot928
