import ArcL2Plan

namespace MalWork773
open ArcsAL Complex Finset

lemma filt_pos (Z : ℝ) (f : ℕ →₀ ℕ) (p : ℕ) (h : (p : ℝ) ≤ Z) :
    (f.filter (fun q : ℕ => (q : ℝ) ≤ Z)) p = f p := by
  rw [Finsupp.filter_apply, if_pos h]

lemma filt_neg (Z : ℝ) (f : ℕ →₀ ℕ) (p : ℕ) (h : ¬ (p : ℝ) ≤ Z) :
    (f.filter (fun q : ℕ => (q : ℝ) ≤ Z)) p = 0 := by
  rw [Finsupp.filter_apply, if_neg h]

lemma sPart_eq_prod (Z : ℝ) (n : ℕ) :
    sPart Z n = (n.factorization.filter (fun p : ℕ => (p : ℝ) ≤ Z)).prod (fun p k => p ^ k) := by
  unfold sPart Finsupp.prod
  rw [Finsupp.support_filter, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  simp only [filt_pos Z _ p (Finset.mem_filter.mp hp).2]

lemma sPart_factorization (Z : ℝ) (n : ℕ) :
    (sPart Z n).factorization = n.factorization.filter (fun p : ℕ => (p : ℝ) ≤ Z) := by
  rw [sPart_eq_prod]
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma sPart_ne_zero (Z : ℝ) (n : ℕ) : sPart Z n ≠ 0 := by
  unfold sPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

lemma sPart_dvd (Z : ℝ) (n : ℕ) : sPart Z n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (sPart_ne_zero Z n) hn.ne', sPart_factorization]
  intro p
  by_cases h : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p h]
  · rw [filt_neg Z _ p h]; exact Nat.zero_le _

theorem srprod (Z : ℝ) (n : ℕ) : sPart Z n * rPart Z n = n := by
  unfold rPart
  exact Nat.mul_div_cancel' (sPart_dvd Z n)

theorem roughr (Z : ℝ) (n : ℕ) : ArcsMS.RZ Z (rPart Z n) = 1 := by
  unfold ArcsMS.RZ
  rw [if_pos]
  intro p hp
  by_contra hle
  push_neg at hle
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ rPart Z n := Nat.dvd_of_mem_primeFactors hp
  have hr0 : rPart Z n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hfac : (rPart Z n).factorization p = 0 := by
    unfold rPart
    rw [Nat.factorization_div (sPart_dvd Z n), sPart_factorization, Finsupp.coe_tsub, Pi.sub_apply,
      filt_pos Z _ p hle, Nat.sub_self]
  have := (Nat.Prime.dvd_iff_one_le_factorization hpr hr0).mp hdvd
  omega

theorem smooths (Z : ℝ) (n p : ℕ) (hp : p ∈ (sPart Z n).primeFactors) : (p : ℝ) ≤ Z := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h0 : (sPart Z n).factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization hpr (sPart_ne_zero Z n)).mp
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [sPart_factorization] at h0
  by_contra h
  exact h0 (filt_neg Z _ p h)

/-- `sPart Z (a * b) = a` when every prime of `a` is `≤ Z` and every prime of `b` is `> Z`. -/
lemma sPart_split (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hB : ∀ p ∈ b.primeFactors, Z < (p : ℝ)) :
    sPart Z (a * b) = a := by
  apply Nat.eq_of_factorization_eq (sPart_ne_zero Z _) ha
  intro p
  rw [sPart_factorization, Nat.factorization_mul ha hb]
  by_cases h : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p h, Finsupp.add_apply]
    have : b.factorization p = 0 := by
      by_contra hne
      have hm : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact absurd (hB p hm) (not_lt.mpr h)
    omega
  · rw [filt_neg Z _ p h]
    by_contra hne
    have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
    exact h (hA p hm)


lemma smooth_of_fixed (Z : ℝ) (a : ℕ) (ha : sPart Z a = a) :
    ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  exact smooths Z a p (ha.symm ▸ hp)

lemma fixed_of_smooth (Z : ℝ) (a : ℕ) (ha : a ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) : sPart Z a = a := by
  simpa using sPart_split Z a 1 ha one_ne_zero hA (by simp)

lemma smooth_dvd_sPart (Z : ℝ) (a n : ℕ) (ha : a ≠ 0) (hn : n ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hd : a ∣ n) : a ∣ sPart Z n := by
  rw [← Nat.factorization_le_iff_dvd ha (sPart_ne_zero Z n), sPart_factorization]
  have hf := (Nat.factorization_le_iff_dvd ha hn).mpr hd
  intro p
  by_cases hp : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p hp]; exact hf p
  · rw [filt_neg Z _ p hp]
    have hz : a.factorization p = 0 := by
      by_contra h
      have hm : p ∈ a.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
      exact hp (hA p hm)
    rw [hz]

lemma smooth_mul (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z)
    (hB : ∀ p ∈ b.primeFactors, (p : ℝ) ≤ Z) :
    ∀ p ∈ (a*b).primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
  · exact hA p (Nat.mem_primeFactors.mpr ⟨hpr, h, ha⟩)
  · exact hB p (Nat.mem_primeFactors.mpr ⟨hpr, h, hb⟩)

lemma smooth_div (Z : ℝ) (n a : ℕ) (ha : a ≠ 0) (hn : n ≠ 0) (hd : a ∣ n)
    (hN : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Z) :
    ∀ p ∈ (n/a).primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  have hd' : n/a ∣ n := Nat.div_dvd_of_dvd hd
  exact hN p (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd', hn⟩)

lemma rough_pos (Z : ℝ) (n : ℕ) (hn : n ≠ 0) : 0 < rPart Z n := by
  have hh := srprod Z n
  have : rPart Z n ≠ 0 := by intro h; rw [h, mul_zero] at hh; exact hn hh.symm
  omega

lemma rough_of_RZ (Z : ℝ) (d : ℕ) (hd : ArcsMS.RZ Z d = 1) :
    ∀ p ∈ d.primeFactors, Z < (p : ℝ) := by
  unfold ArcsMS.RZ at hd
  split_ifs at hd with h
  · exact h
  · norm_num at hd

lemma split_parts (Z : ℝ) (a d : ℕ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hD : ArcsMS.RZ Z d = 1) :
    sPart Z (a*d) = a ∧ rPart Z (a*d) = d := by
  have hs := sPart_split Z a d ha hd hA (rough_of_RZ Z d hD)
  exact ⟨hs, by simp [rPart, hs, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]⟩

lemma s0_smooth (Z : ℝ) (q s0 : ℕ) (hq : 0 < q) (hqZ : (q : ℝ) < Z)
    (hs : ∀ p ∈ s0.primeFactors, p ∣ q) :
    ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  have hpq := Nat.le_of_dvd hq (hs p hp)
  exact (show (p : ℝ) ≤ (q : ℝ) by exact_mod_cast hpq).trans hqZ.le

lemma drop_coprime (q s0 m : ℕ) (χ : DirichletCharacter ℂ q) (z : ℂ) :
    (if s0 ∣ m ∧ Nat.Coprime (m/s0) q then z * χ (m/s0 : ℕ) else 0) =
      if s0 ∣ m then z * χ (m/s0 : ℕ) else 0 := by
  classical
  by_cases hd : s0 ∣ m
  · by_cases hc : Nat.Coprime (m/s0) q
    · simp [hd, hc]
    · have hz : χ (m/s0 : ℕ) = 0 := by
        apply MulChar.map_nonunit
        simpa only [ZMod.isUnit_iff_coprime] using hc
      simp [hd, hc, hz]
  · simp [hd]

lemma phase_mul (h d : ℕ) (w : ℝ) :
    ((h*d : ℕ) : ℂ) ^ ((w : ℂ)*I) =
      (h : ℂ)^((w : ℂ)*I) * (d : ℂ)^((w : ℂ)*I) := by
  simpa only [Nat.cast_mul] using Complex.natCast_mul_natCast_cpow h d ((w : ℂ)*I)

lemma phase_add (m : ℕ) (hm : 0 < m) (v t : ℝ) :
    (m : ℂ)^((v : ℂ)*I) * (m : ℂ)^((t : ℂ)*I) = (m : ℂ)^(((t+v : ℝ) : ℂ)*I) := by
  rw [← Complex.cpow_add _ _ (by exact_mod_cast hm.ne')]
  congr 1
  push_cast
  ring

lemma phase_norm (h : ℕ) (hh : 0 < h) (w : ℝ) : ‖(h : ℂ)^((w : ℂ)*I)‖ = 1 := by
  have he : (h : ℂ) = ((h : ℝ) : ℂ) := by simp
  rw [he, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hh)]
  simp

end MalWork773
