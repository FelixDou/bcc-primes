import CofTIIArith

/-! Bundle for n87: the F982Coef.lean with its private copy
`smooth_mul` of SmoothMultiplier deleted (and `factorCompression`, which the assembly does not use) and replaced by the hypothesis `hSM : SmoothMultiplier`
(node n122, closed, assumed through `--uses n122`); namespace renamed. -/

namespace F991Coef

open Dirty EngineEnd ArcsAL Finset CofTII

/-! ## sPart / rPart facts -/

theorem sPart_eq_prod_superset (Z : ℝ) (m : ℕ) (S : Finset ℕ) (hS : m.primeFactors ⊆ S) :
    sPart Z m = ∏ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ m.factorization p := by
  unfold sPart
  apply Finset.prod_subset (Finset.filter_subset_filter _ hS)
  intro p hpS hpm
  have hp : p ∉ m.primeFactors := by
    intro h; exact hpm (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hpS).2⟩)
  have h0 : m.factorization p = 0 := by
    by_contra hne
    have hmem : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization] at hmem
    exact hp hmem
  rw [h0, pow_zero]

theorem sPart_mul (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sPart Z (a * b) = sPart Z a * sPart Z b := by
  have hS : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha hb
  rw [sPart_eq_prod_superset Z a ((a * b).primeFactors) (by rw [hS]; exact Finset.subset_union_left),
    sPart_eq_prod_superset Z b ((a * b).primeFactors) (by rw [hS]; exact Finset.subset_union_right)]
  unfold sPart
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]

theorem sPart_dvd (Z : ℝ) (n : ℕ) : sPart Z n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  · have h := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    unfold sPart
    conv_rhs => rw [← h]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem rPart_dvd (Z : ℝ) (n : ℕ) : rPart Z n ∣ n := by
  unfold rPart
  exact Nat.div_dvd_of_dvd (sPart_dvd Z n)

theorem sPart_ne_zero (Z : ℝ) (n : ℕ) : sPart Z n ≠ 0 := by
  unfold sPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem sPart_primes_le (Z : ℝ) (n : ℕ) : ∀ p ∈ (sPart Z n).primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ sPart Z n := Nat.dvd_of_mem_primeFactors hp
  unfold sPart at hpd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hpd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
  rw [hpq']; exact (Finset.mem_filter.mp hq).2

theorem sPart_self_of_primes (Z : ℝ) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Z) : sPart Z n = n := by
  have h' := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h'
  unfold sPart
  rw [Finset.filter_true_of_mem h]
  exact h'

theorem sPart_idem (Z : ℝ) (n : ℕ) : sPart Z (sPart Z n) = sPart Z n :=
  sPart_self_of_primes Z _ (sPart_ne_zero Z n) (sPart_primes_le Z n)

theorem sPart_of_rough (Z : ℝ) (t : ℕ) (h : ∀ p ∈ t.primeFactors, Z < (p : ℝ)) :
    sPart Z t = 1 := by
  unfold sPart
  rw [Finset.filter_false_of_mem (fun p hp => not_le.mpr (h p hp)), Finset.prod_empty]

theorem rPart_rough (Z : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∀ p ∈ (rPart Z n).primeFactors, Z < (p : ℝ) := by
  intro p hp
  by_contra hle
  replace hle := not_lt.mp hle
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpr : p ∣ rPart Z n := Nat.dvd_of_mem_primeFactors hp
  have hsr : sPart Z n * rPart Z n = n := Nat.mul_div_cancel' (sPart_dvd Z n)
  have hpn : p ∣ n := dvd_trans hpr (rPart_dvd Z n)
  have hpF : p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn⟩, hle⟩
  have hps : p ^ n.factorization p ∣ sPart Z n := by
    unfold sPart; exact Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hpF
  have hdvd : p ^ (n.factorization p + 1) ∣ n := by
    have h2 : p ^ n.factorization p * p ∣ sPart Z n * rPart Z n := mul_dvd_mul hps hpr
    rw [hsr] at h2
    rw [pow_succ]; exact h2
  exact Nat.pow_succ_factorization_not_dvd hn hpp hdvd

theorem rough_of_RZ_ne (Z : ℝ) (d : ℕ) (h : ArcsMS.RZ Z d ≠ 0) :
    ∀ p ∈ d.primeFactors, Z < (p : ℝ) := by
  unfold ArcsMS.RZ at h
  by_contra hc
  exact h (if_neg hc)

theorem Gs_mul (x : ℝ) (fa : ℕ) (g0 : ℕ → ℂ) (s : ℕ) (hfa : 0 < fa) :
    Gs x fa g0 (fa * s) = if (s : ℝ) ≤ x ^ (1 / 100 : ℝ) then g0 s else 0 := by
  unfold Gs
  rw [Nat.mul_div_cancel_left _ hfa]
  simp only [Nat.dvd_mul_right, true_and]

theorem productCoefficient (hSM : SmoothMultiplier) : ProductCoefficient := by
  intro x κ H fa n g0 hfa hn hs
  set Z := Rough.Zc x κ with hZ
  set s := sPart Z n with hsdef
  set r := rPart Z n with hrdef
  have hfa0 : fa ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hs0 : s ≠ 0 := sPart_ne_zero Z n
  have hsr : s * r = n := Nat.mul_div_cancel' (sPart_dvd Z n)
  have hr0 : r ≠ 0 := by
    rintro h; rw [h, mul_zero] at hsr; exact hn0 hsr.symm
  obtain ⟨hsm, hrm⟩ := hSM Z fa n hfa hn hs
  have hN : fa * n = fa * s * r := by rw [← hsr]; ring
  have hfs0 : fa * s ≠ 0 := mul_ne_zero hfa0 hs0
  have hrr := rPart_rough Z n hn0
  set F : ℕ → ℂ := fun m => Acf x κ (Gs x fa g0) m * Bcf x κ H (fa * n / m) with hF
  have hval : ∀ d ∈ r.divisors, F (fa * s * d) =
      (if (s : ℝ) ≤ x ^ (1 / 100 : ℝ) then g0 s else 0) *
      (((if (((r / d).divisors.card : ℕ) : ℝ) ≤ H then
          CofPlan.bU x κ d * CofPlan.eR x κ (r / d) else 0 : ℝ) : ℂ)) := by
    intro d hd
    have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hdrough : ∀ p ∈ d.primeFactors, Z < (p : ℝ) :=
      fun p hp => hrr p (Nat.primeFactors_mono hdr hr0 hp)
    have hsp : sPart Z (fa * s * d) = fa * s := by
      rw [sPart_mul Z (fa * s) d hfs0 hd0, sPart_mul Z fa s hfa0 hs0, hs, hsdef, sPart_idem,
        sPart_of_rough Z d hdrough, mul_one]
    have hrp : rPart Z (fa * s * d) = d := by
      unfold rPart; rw [hsp, Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hfs0)]
    have hk : fa * n / (fa * s * d) = r / d := by
      rw [hN, Nat.mul_div_mul_left r d (Nat.pos_of_ne_zero hfs0)]
    simp only [hF]
    unfold Acf Bcf
    rw [hsp, hrp, hk, Gs_mul x fa g0 s (Nat.pos_of_ne_zero hfa0)]
    split_ifs <;> push_cast <;> ring
  have hsub : (r.divisors).image (fun d => fa * s * d) ⊆ (fa * n).divisors := by
    intro m hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
    rw [Nat.mem_divisors]
    refine ⟨?_, mul_ne_zero hfa0 hn0⟩
    rw [hN]; exact mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hd)
  have hzero : ∀ m ∈ (fa * n).divisors, m ∉ (r.divisors).image (fun d => fa * s * d) → F m = 0 := by
    intro m hm hnot
    by_contra hFm
    simp only [hF] at hFm
    have hB : Bcf x κ H (fa * n / m) ≠ 0 := right_ne_zero_of_mul hFm
    unfold Bcf at hB
    have hE : CofPlan.eR x κ (fa * n / m) ≠ 0 := by
      intro h; apply hB; rw [h]; simp
    unfold CofPlan.eR at hE
    have hkr := rough_of_RZ_ne Z _ (right_ne_zero_of_mul hE)
    have hmd : m ∣ fa * n := Nat.dvd_of_mem_divisors hm
    have hm0 : m ≠ 0 := (Nat.pos_of_mem_divisors hm).ne'
    have hmk : m * (fa * n / m) = fa * n := Nat.mul_div_cancel' hmd
    have hk0 : fa * n / m ≠ 0 := by
      intro h; rw [h, mul_zero] at hmk; exact (mul_ne_zero hfa0 hn0) hmk.symm
    have h1 : sPart Z (fa * n) = sPart Z m := by
      conv_lhs => rw [← hmk]
      rw [sPart_mul Z m _ hm0 hk0, sPart_of_rough Z _ hkr, mul_one]
    rw [hsm] at h1
    have hmsr : sPart Z m * rPart Z m = m := Nat.mul_div_cancel' (sPart_dvd Z m)
    apply hnot
    apply Finset.mem_image.mpr
    refine ⟨rPart Z m, ?_, ?_⟩
    · rw [Nat.mem_divisors]
      refine ⟨⟨fa * n / m, ?_⟩, hr0⟩
      have hcalc : fa * s * r = fa * s * (rPart Z m * (fa * n / m)) := by
        calc fa * s * r = fa * n := hN.symm
          _ = m * (fa * n / m) := hmk.symm
          _ = (sPart Z m * rPart Z m) * (fa * n / m) := by rw [hmsr]
          _ = (fa * s * rPart Z m) * (fa * n / m) := by rw [← h1]
          _ = fa * s * (rPart Z m * (fa * n / m)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfs0) hcalc
    · show fa * s * rPart Z m = m
      rw [h1]; exact hmsr
  have hRHS : ∑ m ∈ (fa * n).divisors, F m = ∑ d ∈ r.divisors, F (fa * s * d) := by
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfs0) hab
  have hgoal : c3H x κ H g0 n = ∑ d ∈ r.divisors, F (fa * s * d) := by
    rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
    unfold c3H
    rw [← hZ, ← hsdef, ← hrdef]
    by_cases hE : (s : ℝ) ≤ x ^ (1 / 100 : ℝ)
    · rw [if_pos hE, if_pos hE, Complex.ofReal_sum]
    · rw [if_neg hE, if_neg hE, zero_mul]
  exact hgoal.trans hRHS.symm

end F991Coef
