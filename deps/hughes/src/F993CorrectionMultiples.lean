import F993MeanBound
noncomputable section
open Classical Finset Real CofTypeI959 F993Mean
namespace F993CorrectionA

theorem aU_abs (x κ : ℝ) (n : ℕ) : |CofPlan.aU x κ n| ≤ 1 := by
  have hμ : |CofPlan.mu n| ≤ 1 := by
    unfold CofPlan.mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  unfold CofPlan.aU CofPlan.muLe ArcsMS.RZ
  split_ifs <;> simp_all

theorem aU_squarefree (x κ : ℝ) (n : ℕ) (h : CofPlan.aU x κ n ≠ 0) : Squarefree n := by
  apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
  intro hz
  apply h
  simp [CofPlan.aU, CofPlan.muLe, CofPlan.mu, hz]

theorem aU_rough (x κ : ℝ) (n : ℕ) (h : CofPlan.aU x κ n ≠ 0) (hn : 1 ≤ n) :
    ∀ p : ℕ, p.Prime → p ∣ n → Rough.Zc x κ < (p : ℝ) := by
  have hc : ∀ p ∈ n.primeFactors, Rough.Zc x κ < (p : ℝ) := by
    by_contra hh
    have hR : ArcsMS.RZ (Rough.Zc x κ) n = 0 := by unfold ArcsMS.RZ; rw [if_neg hh]
    exact h (by simp only [CofPlan.aU,hR,mul_zero])
  intro p hp hpd
  exact hc p (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩)

theorem phi_prime_div (p n : ℕ) (hp : p.Prime) (hs : Squarefree n) (hpd : p ∣ n) :
    (n.totient : ℝ) = ((p : ℝ)-1)*(n/p).totient := by
  have he : p*(n/p) = n := Nat.mul_div_cancel' hpd
  have hsq : Squarefree (p*(n/p)) := by rwa [he]
  have hc := Nat.coprime_of_squarefree_mul hsq
  have hφ : n.totient = p.totient*(n/p).totient := by
    rw [← Nat.totient_mul hc,he]
  rw [hφ,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]

theorem multiples_bound (M p : ℕ) (hp : p.Prime) :
    (∑ d ∈ (Icc 1 M).filter (fun d => Squarefree d ∧ p ∣ d), rho d) ≤
      (∑ a ∈ Icc 1 M, rho a)/((p : ℝ)-1) := by
  let D := (Icc 1 M).filter (fun d => Squarefree d ∧ p ∣ d)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hi : Set.InjOn (fun d : ℕ => d/p) D := by
    intro d hd e he hde
    change d/p = e/p at hde
    have hdd := (mem_filter.mp hd).2.2
    have hed := (mem_filter.mp he).2.2
    calc
      d = p*(d/p) := (Nat.mul_div_cancel' hdd).symm
      _ = p*(e/p) := by rw [hde]
      _ = e := Nat.mul_div_cancel' hed
  have hmap : D.image (fun d => d/p) ⊆ Icc 1 M := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨hdI,hdC⟩ := mem_filter.mp hd
    have hdpos : 0 < d := by have := (mem_Icc.mp hdI).1; omega
    have hq := Nat.div_pos (Nat.le_of_dvd hdpos hdC.2) hp.pos
    exact mem_Icc.mpr ⟨by omega,(Nat.div_le_self _ _).trans (mem_Icc.mp hdI).2⟩
  have heq (d : ℕ) (hd : d ∈ D) : rho d = rho (d/p)/((p : ℝ)-1) := by
    have h := phi_prime_div p d hp (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
    rw [rho,h,rho]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  calc
    _ ≤ ∑ a ∈ Icc 1 M, rho a/((p : ℝ)-1) := by
      apply sum_le_sum_of_injOn (fun d : ℕ => d/p) hi hmap
      · intro d hd
        exact (heq d hd).le
      · intro a ha hn
        unfold rho
        positivity
    _ = _ := (sum_div _ _ _).symm

end F993CorrectionA
