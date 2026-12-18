import F993AnalyticTools
import F993TailSum
import F993Reciprocal
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL CofTypeI959 CofTypeICoarse959 CofTypeIAssembly972
namespace F993LargeTail

theorem main : LargeTail := by
  intro hCoeff hSum hTail hAp K0 θ κ A fa v1 hK hθ hθ1 hA hfa Cflat hCf ν hν
  let B := badModulus fa ν
  have hB0 : B ≠ 0 := Nat.mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hν)
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hB0
  obtain ⟨CT0,hTail⟩ := hTail B hB1
  let CT : ℝ := max CT0 0
  have hCT : 0 ≤ CT := le_max_right _ _
  obtain ⟨CA,xA,hCA,hProg⟩ := F993AnalyticTools.progression hAp K0 θ fa v1 ν hK hθ hθ1 hfa hν
  refine ⟨4*CA*CT, max xA (max (Real.exp 1) ((fa : ℝ)^(100/3 : ℝ))), ?_⟩
  intro x hx X hX ξ γ g hBands hV hBf hξ hγ hg
  have hxA : xA ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hxfa : (fa : ℝ)^(100/3 : ℝ) ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hxe
  let L := Real.log x
  let Y := classCutoff x A
  let Q := cutoff x
  let S := (Icc 1 Q).filter (fun y => Y < (badPart B y : ℝ))
  let U := (Icc 1 Q).filter (fun u => supportedOn B u ∧ Y < (u : ℝ))
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hLp : 0 < L := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hL1 (by linarith : (0 : ℝ) ≤ 2*A+10)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa only [Nat.cast_one] using (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 9/20)))
  have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQpow : (Q : ℝ) ≤ x^(9/20 : ℝ) := Nat.floor_le (by positivity)
  have hfaPow : (fa : ℝ) ≤ x^(3/100 : ℝ) := by
    calc
      _ = ((fa : ℝ)^(100/3 : ℝ))^(3/100 : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg fa)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hxfa (by norm_num)
  have hlogQ : Real.log Q ≤ L := by
    have hh := Real.log_le_log hQp hQpow
    rw [Real.log_rpow hxpos] at hh
    linarith
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ1)
  have hrecip : (∑ z ∈ Icc 1 Q, (z.divisors.card : ℝ)/z) ≤ 4*L^2 := by
    apply (F993Reciprocal.bound Q).trans
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log Q)
      (by linarith : 1+Real.log Q ≤ 2*L) 2
    nlinarith
  have htail : (∑ u ∈ U, (TypeI.tau 4 u : ℝ)/u) ≤ CT*Y^(-(1/2 : ℝ)) := by
    have hh := hTail Y (Q : ℝ) hY1
    have hh' : (∑ u ∈ U, (TypeI.tau 4 u : ℝ)/u) ≤ CT0*Y^(-(1/2 : ℝ)) := by simpa using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_left CT0 0) (by positivity))
  have hrect : (∑ y ∈ S, (y.divisors.card : ℝ)/y) ≤
      (CT*Y^(-(1/2 : ℝ)))*(4*L^2) := by
    exact (F993TailSum.rectangle B Q Y hB0).trans
      (mul_le_mul htail hrecip (sum_nonneg (fun z _ => by positivity)) (by positivity))
  have hc := hCoeff x κ g hx1 hg
  have hpoint : ∀ y ∈ S,
      ‖W x κ g y * ∑ N ∈ (Icc (lower x fa ν) (upper x fa ν)).filter
        (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa*y : ℕ) : ℤ)]), TypeI.Fb X ξ γ N‖ ≤
      CA*x*((y.divisors.card : ℝ)/y) := by
    intro y hy
    have hy1 := (mem_Icc.mp (mem_filter.mp hy).1).1
    have hyp : (0 : ℝ) < y := by exact_mod_cast hy1
    by_cases hw : W x κ g y = 0
    · rw [hw,zero_mul,norm_zero]; positivity
    have hySupp := (hc.2.1 y hw).2
    have hq1 : 1 ≤ fa*y := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hqPow : ((fa*y : ℕ) : ℝ) ≤ x^(9/20 : ℝ) := by
      calc
        _ = (fa : ℝ)*(y : ℝ) := Nat.cast_mul _ _
        _ ≤ x^(3/100 : ℝ)*x^(21/50 : ℝ) :=
          mul_le_mul hfaPow hySupp (Nat.cast_nonneg y) (by positivity)
        _ = _ := by rw [← Real.rpow_add hxpos]; norm_num
    have hp := hProg x hxA X hX (L^Cflat) ξ γ (fa*y) hBands hV hBf hξ hγ hq1 hqPow
    have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
    have hden : (y : ℝ) ≤ ((fa*y : ℕ) : ℝ) := by push_cast; nlinarith
    have hdiv : CA*x/((fa*y : ℕ) : ℝ) ≤ CA*x/y := div_le_div_of_nonneg_left (by positivity) hyp hden
    calc
      _ = ‖W x κ g y‖*‖∑ N ∈ (Icc (lower x fa ν) (upper x fa ν)).filter
        (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa*y : ℕ) : ℤ)]), TypeI.Fb X ξ γ N‖ := norm_mul _ _
      _ ≤ ‖W x κ g y‖*∑ N ∈ (Icc (lower x fa ν) (upper x fa ν)).filter
        (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa*y : ℕ) : ℤ)]), ‖TypeI.Fb X ξ γ N‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ (y.divisors.card : ℝ)*(CA*x/y) :=
        mul_le_mul (hc.1 y) (hp.trans hdiv) (sum_nonneg (fun N _ => norm_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hYPow : Y^(-(1/2 : ℝ)) = L^(-A-5) := by
    change (L^(2*A+10))^(-(1/2 : ℝ)) = _
    rw [← Real.rpow_mul hLp.le]
    congr 1; ring
  have hProd : L^(-A-5)*L^2 = L^(-A-3) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hLp]
    norm_num
    congr 1; ring
  change ‖∑ y ∈ S, W x κ g y * ∑ N ∈ (Icc (lower x fa ν) (upper x fa ν)).filter
    (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa*y : ℕ) : ℤ)]), TypeI.Fb X ξ γ N‖ ≤ 4*CA*CT*x*L^(-A)
  calc
    _ ≤ ∑ y ∈ S, ‖W x κ g y * ∑ N ∈ (Icc (lower x fa ν) (upper x fa ν)).filter
      (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa*y : ℕ) : ℤ)]), TypeI.Fb X ξ γ N‖ := norm_sum_le _ _
    _ ≤ ∑ y ∈ S, CA*x*((y.divisors.card : ℝ)/y) := sum_le_sum hpoint
    _ = CA*x*∑ y ∈ S, (y.divisors.card : ℝ)/y := (mul_sum _ _ _).symm
    _ ≤ CA*x*((CT*Y^(-(1/2 : ℝ)))*(4*L^2)) := mul_le_mul_of_nonneg_left hrect (by positivity)
    _ = 4*CA*CT*x*(L^(-A-5)*L^2) := by rw [hYPow]; ring
    _ = 4*CA*CT*x*L^(-A-3) := by rw [hProd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)

end F993LargeTail
