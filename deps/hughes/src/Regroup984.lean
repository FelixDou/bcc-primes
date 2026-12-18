import BadSum984
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL CofTypeI959 CofTypeICoarse959 CofTypeIAssembly972
namespace CofRegroup984

theorem main : Regroup := by
  intro hCoeff hRes hAffine hClass X ξ γ g x κ A fa ν hx hA hfa hν hlo hg hcop
  let Q := cutoff x
  let B := badModulus fa ν
  let Y := classCutoff x A
  let F : ℕ → ℂ := fun N => TypeI.Fb X (sig ξ) γ N
  let G : ℕ → ℂ := fun y => W x κ g y *
    ∑ N ∈ (Icc (lower x fa ν) (upper x fa ν)).filter
      (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa*y : ℕ) : ℤ)]), F N
  have hB0 : B ≠ 0 := Nat.mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hν)
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hB0
  have hcoeff := hCoeff x κ g hx hg
  have hsupport : ∀ y, W x κ g y ≠ 0 → 1 ≤ y ∧ y ≤ Q := by
    intro y hy
    obtain ⟨hy1,hyx⟩ := hcoeff.2.1 y hy
    refine ⟨hy1, Nat.le_floor (hyx.trans ?_)⟩
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hY : 0 ≤ Y := Real.rpow_nonneg (Real.log_nonneg hx) _
  have hFsupport : ∀ y, G y ≠ 0 → 1 ≤ y ∧ y ≤ Q := by
    intro y hy
    exact hsupport y (mul_ne_zero_iff.mp hy).1
  have htrunc : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊,
      truncated x κ g n = ∑ y ∈ Icc 1 Q, if y ∣ n then W x κ g y else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by have hh := (mem_Ioc.mp hn).1; omega
    unfold truncated
    calc
      _ = ∑ y ∈ n.divisors ∩ Icc 1 Q, W x κ g y := by
        symm
        apply sum_subset inter_subset_left
        intro y hy hyn
        by_contra hw
        have hs := hsupport y hw
        exact hyn (mem_inter.mpr ⟨hy,mem_Icc.mpr hs⟩)
      _ = ∑ y ∈ (Icc 1 Q).filter (fun y => y ∣ n), W x κ g y := by
        congr 1
        ext y
        simp only [mem_inter, Nat.mem_divisors, mem_Icc, mem_filter]
        aesop
      _ = _ := by rw [sum_filter]
  have hsum : CofPlan.Sfa X ξ γ fa ν x (truncated x κ g) = ∑ y ∈ Icc 1 Q, G y := by
    unfold CofPlan.Sfa
    calc
      _ = ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊,
          (∑ y ∈ Icc 1 Q, if y ∣ n then W x κ g y else 0) * F (((fa : ℤ)*n+ν).toNat) := by
        apply sum_congr rfl
        intro n hn
        rw [htrunc n hn]
      _ = ∑ y ∈ Icc 1 Q, W x κ g y *
          ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n => y ∣ n), F (((fa : ℤ)*n+ν).toNat) := by
        simp_rw [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro y hy
        rw [mul_sum, sum_filter]
        apply sum_congr rfl
        intro n hn
        by_cases hd : y ∣ n <;> simp [hd]
      _ = _ := by
        apply sum_congr rfl
        intro y hy
        rw [hAffine F fa y ν ⌊x⌋₊ ⌊2*x⌋₊ hfa (mem_Icc.mp hy).1 hlo]
        rfl
  have hsplit : (∑ y ∈ Icc 1 Q, G y) =
      (∑ y ∈ (Icc 1 Q).filter (fun y => (badPart B y : ℝ) ≤ Y), G y) +
        largePart X (sig ξ) γ g x κ A fa ν := by
    unfold largePart
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    by_cases h : Y < (badPart B y : ℝ)
    · have hn : ¬ (badPart B y : ℝ) ≤ Y := not_le.mpr h
      simp [h,hn,G,B,Y,F]
    · have hn : (badPart B y : ℝ) ≤ Y := le_of_not_gt h
      simp [h,hn,G,B,Y,F]
  have hsmall : (∑ y ∈ (Icc 1 Q).filter (fun y => (badPart B y : ℝ) ≤ Y), G y) =
      classLeft X (sig ξ) γ g x κ A fa ν := by
    rw [CofBadSum984.reindex B Q Y hB0 hY G hFsupport]
    unfold classLeft
    apply sum_congr rfl
    intro u hu
    have huS : supportedOn B u := (mem_filter.mp hu).2
    have hdB : fa ∣ B := dvd_mul_right _ _
    have hs := hClass hRes X (sig ξ) γ g x κ fa B u Q (lower x fa ν) (upper x fa ν) ν
      hfa hB1 hdB huS hcop
    simpa only [G,F,Nat.mul_assoc,units] using hs
  exact hsum.trans (hsplit.trans (congrArg (fun z => z+largePart X (sig ξ) γ g x κ A fa ν) hsmall))

end CofRegroup984
