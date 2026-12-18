import TypeIPieces972
import F993CorrectionMultiples
noncomputable section
namespace F993CorrectionCertB
theorem reciprocal_product (a b : Real) : (1/(a*b))*1 = (1/a)*(1/b) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem divide_square (s t : Real) : (s/t)^2 = s^2*(1/t^2) := by
  rw [div_pow]
  ring
theorem tail_scale (s z : Real) : s^2*(8/z) = 8*s^2/z := by ring
theorem final_scale (d l z : Real) :
  8*(d*(1+l))^2/z = (8*d^2)*(1+l)^2/z := by ring
end F993CorrectionCertB

noncomputable section
open Classical Finset Real CofTypeI959 F993Mean
namespace F993CorrectionB

theorem gcd_factor_abs (d e : ℕ) (hd : 1 ≤ d) :
    |((d.gcd e).totient : ℝ)/(d.gcd e : ℝ)-1| ≤ 1 := by
  have hg : (0 : ℝ) < d.gcd e := by
    exact_mod_cast Nat.gcd_pos_of_pos_left e (by omega : 0 < d)
  have hφ : ((d.gcd e).totient : ℝ) ≤ (d.gcd e : ℝ) := by
    exact_mod_cast Nat.totient_le (d.gcd e)
  have hq0 : (0 : ℝ) ≤ (d.gcd e).totient/(d.gcd e : ℝ) := by positivity
  have hq1 : ((d.gcd e).totient : ℝ)/(d.gcd e : ℝ) ≤ 1 :=
    (div_le_one hg).mpr hφ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cover (x κ : ℝ) (M N d e : ℕ)
    (hd : d ∈ Icc 1 M) (he : e ∈ Icc 1 M) :
    |if Nat.Coprime (d*e) N then
      CofPlan.aU x κ d*CofPlan.aU x κ e/((d.totient : ℝ)*e.totient)*
        (((d.gcd e).totient : ℝ)/(d.gcd e : ℝ)-1) else 0| ≤
    ∑ p ∈ (Icc 1 M).filter (fun p : ℕ => p.Prime ∧ Rough.Zc x κ < (p : ℝ)),
      if Squarefree d ∧ p ∣ d ∧ Squarefree e ∧ p ∣ e then rho d*rho e else 0 := by
  have hnonneg : 0 ≤ ∑ p ∈ (Icc 1 M).filter
      (fun p : ℕ => p.Prime ∧ Rough.Zc x κ < (p : ℝ)),
      if Squarefree d ∧ p ∣ d ∧ Squarefree e ∧ p ∣ e then rho d*rho e else 0 := by
    apply sum_nonneg
    intro p hp
    split_ifs <;> (try unfold rho) <;> positivity
  by_cases hN : Nat.Coprime (d*e) N
  · rw [if_pos hN]
    by_cases hzD : CofPlan.aU x κ d = 0
    · simpa only [hzD,zero_mul,zero_div,abs_zero] using hnonneg
    by_cases hzE : CofPlan.aU x κ e = 0
    · simpa only [hzE,mul_zero,zero_div,zero_mul,abs_zero] using hnonneg
    by_cases hcop : Nat.Coprime d e
    · simpa only [hcop.gcd_eq_one,Nat.totient_one,Nat.cast_one,div_one,
        sub_self,mul_zero,abs_zero] using hnonneg
    obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hsD := F993CorrectionA.aU_squarefree x κ d hzD
    have hsE := F993CorrectionA.aU_squarefree x κ e hzE
    have hpP : p ∈ (Icc 1 M).filter
        (fun p : ℕ => p.Prime ∧ Rough.Zc x κ < (p : ℝ)) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le,?_⟩,
        hp,F993CorrectionA.aU_rough x κ d hzD (mem_Icc.mp hd).1 p hp hpd⟩
      exact (Nat.le_of_dvd (by have := (mem_Icc.mp hd).1; omega) hpd).trans
        (mem_Icc.mp hd).2
    have hnum : |CofPlan.aU x κ d| * |CofPlan.aU x κ e| ≤ (1 : ℝ) := by
      have h := mul_le_mul (F993CorrectionA.aU_abs x κ d)
        (F993CorrectionA.aU_abs x κ e) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa only [one_mul] using h
    have hden : (0 : ℝ) ≤ (d.totient : ℝ)*e.totient := by positivity
    calc
      _ = (|CofPlan.aU x κ d| * |CofPlan.aU x κ e|)/
          ((d.totient : ℝ)*e.totient)*
          |((d.gcd e).totient : ℝ)/(d.gcd e : ℝ)-1| := by
        rw [abs_mul,abs_div,abs_mul,abs_of_nonneg hden]
      _ ≤ (1/((d.totient : ℝ)*e.totient))*1 :=
        mul_le_mul (div_le_div_of_nonneg_right hnum hden)
          (gcd_factor_abs d e (mem_Icc.mp hd).1) (abs_nonneg _) (by positivity)
      _ = rho d*rho e := by
        simpa only [rho] using F993CorrectionCertB.reciprocal_product
          (d.totient : ℝ) (e.totient : ℝ)
      _ = (if Squarefree d ∧ p ∣ d ∧ Squarefree e ∧ p ∣ e then
          rho d*rho e else 0) := (if_pos ⟨hsD,hpd,hsE,hpe⟩).symm
      _ ≤ _ := by
        apply single_le_sum _ hpP
        intro q hq
        split_ifs <;> (try unfold rho) <;> positivity
  · rw [if_neg hN,abs_zero]
    exact hnonneg

theorem incidence (M p : ℕ) :
    (∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
      if Squarefree d ∧ p ∣ d ∧ Squarefree e ∧ p ∣ e then rho d*rho e else 0) =
    (∑ d ∈ (Icc 1 M).filter (fun d => Squarefree d ∧ p ∣ d), rho d)^2 := by
  simp only [sum_filter]
  rw [pow_two,Finset.sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro e he
  by_cases hdC : Squarefree d ∧ p ∣ d <;>
    by_cases heC : Squarefree e ∧ p ∣ e <;> simp [← and_assoc,hdC,heC]

end F993CorrectionB
