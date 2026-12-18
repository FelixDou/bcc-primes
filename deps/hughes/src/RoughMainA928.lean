import RoughRootTools928

open Filter Finset
open scoped Topology

namespace RoughRoot928

theorem mainA (hD : RoughPlan.AsmD) (hE : RoughPlan.AsmE)
    (hm : RoughPlan.MuOverN) (hl : RoughPlan.MuLogOverN) : Rough.MainA := by
  intro hP κ cA A hκ hκ1 hcA hA
  obtain ⟨K, hK, hbase⟩ := assembly hD hE hP κ cA hκ hκ1 hcA
  obtain ⟨Cm, hmrate⟩ := hm.2 hP (A + 2) (by linarith)
  obtain ⟨Cl, hlrate⟩ := hl.2 hP (A + 2) (by linarith)
  let B := |Cm| + |Cl|
  let P := B * (10 : ℝ) ^ (A + 2) + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBm : Cm ≤ B := (le_abs_self Cm).trans (by dsimp [B]; linarith [abs_nonneg Cl])
  have hBl : Cl ≤ B := (le_abs_self Cl).trans (by dsimp [B]; linarith [abs_nonneg Cm])
  have hP1 : 1 ≤ P := by
    have : 0 ≤ B * (10 : ℝ) ^ (A + 2) := by positivity
    dsimp [P]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hC : K ≤ K * P := by nlinarith
  have ht := Real.tendsto_log_atTop.eventually (tail_le_power_eventual κ (A + 2) hκ)
  have hout : ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x →
      |Rough.Dsum x κ N| ≤ (K * P) * Real.log x ^ (-A) ∧
      |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
        (K * P) * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
          (K * P) * Real.log x ^ (-A) := by
    filter_upwards [hbase, ht] with x hb htail
    intro N hN hNx
    have hx := hb.1
    have hL := hb.2.1
    have hL0 : 0 < Real.log x := by linarith
    have hW := hb.2.2.1
    let ε := B * (Real.log x / 10) ^ (-(A + 2))
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    have hr : ∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
        |∑ n ∈ Icc 1 ⌊t⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε := by
      intro t ht
      have ht2 : 2 ≤ t := hW.trans ht
      have hm0 := hmrate t ht2
      have hl0 := hlrate t ht2
      have hpow := pnt_monotone hx hL0 ht (by linarith : 0 ≤ A + 2)
      have hm1 : Cm * Real.log t ^ (-(A + 2)) ≤ B * (Real.log x / 10) ^ (-(A + 2)) :=
        (mul_le_mul_of_nonneg_right hBm (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)).trans
          (mul_le_mul_of_nonneg_left hpow hB)
      have hl1 : Cl * Real.log t ^ (-(A + 2)) ≤ B * (Real.log x / 10) ^ (-(A + 2)) :=
        (mul_le_mul_of_nonneg_right hBl (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)).trans
          (mul_le_mul_of_nonneg_left hpow hB)
      exact ⟨hm0.trans hm1, hl0.trans hl1⟩
    obtain ⟨hd, he⟩ := hb.2.2.2 N hN hNx ε hε hr
    have hs : ε + Real.exp (-(Real.log x ^ κ) / 20) ≤ P * Real.log x ^ (-(A + 2)) := by
      dsimp [ε, P]
      rw [power_rate_scale _ _ hL0]
      nlinarith
    have hw := power_rate_weight (Real.log x) A hL
    have hd1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hK0 hL0.le)
    have he1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hK0 (sq_nonneg (Real.log x)))
    have hd2 : K * Real.log x * (P * Real.log x ^ (-(A + 2))) ≤
        (K * P) * Real.log x ^ (-A) := by
      calc
        _ = (K * P) * (Real.log x * Real.log x ^ (-(A + 2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hw.1 (by positivity)
    have he2 : K * Real.log x ^ 2 * (P * Real.log x ^ (-(A + 2))) =
        (K * P) * Real.log x ^ (-A) := by
      calc
        _ = (K * P) * (Real.log x ^ 2 * Real.log x ^ (-(A + 2))) := by ring
        _ = _ := by rw [hw.2]
    have hQ : 0 ≤ Real.log x / Rough.Zc x κ := div_nonneg hL0.le (Real.exp_pos _).le
    constructor
    · exact hd.trans (hd1.trans hd2)
    · exact he.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hQ) (cZ_nonneg _))
        (he1.trans he2.le))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hout
  exact ⟨K * P, x0, hx0⟩


end RoughRoot928
