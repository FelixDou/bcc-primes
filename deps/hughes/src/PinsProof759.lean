import ArcL2Pins

/-! Proof of `ArcsALPins.Pins` (ArcL2, step 1). Fresh namespace `PinsProof759`. -/

namespace PinsProof759

open ArcsAL ArcsALPins Complex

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
  apply Nat.prod_pow_factorization_eq_self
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

theorem srprod : SRProd := fun Z n => by
  unfold rPart
  exact Nat.mul_div_cancel' (sPart_dvd Z n)

theorem roughr : RoughR := fun Z n => by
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

theorem smooths : SmoothS := fun Z n p hp => by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h0 : (sPart Z n).factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization hpr (sPart_ne_zero Z n)).mp
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [sPart_factorization] at h0
  by_contra h
  exact h0 (filt_neg Z _ p h)

theorem atzero : AtZero := fun Z => by
  refine ⟨?_, ?_, ?_⟩
  · simp [sPart]
  · simp [rPart, sPart]
  · simp [ArcsMS.RZ]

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

lemma pf_le {a : ℕ} (ha : a ≠ 0) (p : ℕ) (hp : p ∈ a.primeFactors) : p ≤ a :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.dvd_of_mem_primeFactors hp)

theorem values : Values := by
  have h10 : ∀ p ∈ (10 : ℕ).primeFactors, (p : ℝ) ≤ 5 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := pf_le (by norm_num) p hp
    interval_cases p <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; norm_num at hpr; done) | (exfalso; norm_num at hd; done)
  have h1 : ∀ p ∈ (1 : ℕ).primeFactors, (5 : ℝ) < (p : ℝ) := by simp
  have h3 : ∀ p ∈ (3 : ℕ).primeFactors, (p : ℝ) ≤ 3 := by
    intro p hp
    have hle := pf_le (by norm_num) p hp
    exact_mod_cast hle
  have h5 : ∀ p ∈ (5 : ℕ).primeFactors, (3 : ℝ) < (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := pf_le (by norm_num) p hp
    interval_cases p <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; norm_num at hpr; done) | (exfalso; norm_num at hd; done)
  have h4 : ∀ p ∈ (4 : ℕ).primeFactors, (p : ℝ) ≤ 2 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := pf_le (by norm_num) p hp
    interval_cases p <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; norm_num at hpr; done) | (exfalso; norm_num at hd; done)
  have h3' : ∀ p ∈ (3 : ℕ).primeFactors, (2 : ℝ) < (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := pf_le (by norm_num) p hp
    interval_cases p <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; norm_num at hpr; done) | (exfalso; norm_num at hd; done)
  have s1 : sPart 5 10 = 10 := by
    have := sPart_split 5 10 1 (by norm_num) (by norm_num) h10 h1
    simpa using this
  have s2 : sPart 3 15 = 3 := by
    have := sPart_split 3 3 5 (by norm_num) (by norm_num) h3 h5
    simpa using this
  have s3 : sPart 2 12 = 4 := by
    have := sPart_split 2 4 3 (by norm_num) (by norm_num) h4 h3'
    simpa using this
  refine ⟨s1, ?_, s2, ?_, ?_, s3, ?_⟩
  · simp [rPart, s1]
  · simp [rPart, s2]
  · unfold ArcsMS.RZ
    rw [if_neg]
    intro h
    have h5p : (5 : ℕ) ∈ (5 : ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by norm_num, dvd_refl 5, by norm_num⟩
    have := h 5 h5p
    norm_num at this
  · simp [rPart, s3]

lemma conj_cpow_vI (m : ℤ) (hm : 0 < m) (v : ℝ) :
    starRingEnd ℂ ((m : ℂ) ^ ((v : ℂ) * I)) = (m : ℂ) ^ (((-v : ℝ) : ℂ) * I) := by
  have hm' : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
  have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [hm', cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
    cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.exp_conj, map_mul, map_mul,
    ← ofReal_log hpos.le, conj_ofReal, conj_ofReal, conj_I]
  congr 1
  push_cast
  ring

theorem admconj : AdmConj := by
  intro x κ M α hM ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg, hα⟩
  refine ⟨-v, M1, M2, fun n => starRingEnd ℂ (g0 n), by rwa [abs_neg], hM1, h12, hM2,
    fun n => by rw [Complex.norm_conj]; exact hg n, fun m => ?_⟩
  show starRingEnd ℂ (α m) = _
  rw [hα m]
  by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
  · have hm : (0 : ℤ) < m := by
      have : (0 : ℝ) < (m : ℝ) := by linarith [hc.1]
      exact_mod_cast this
    rw [if_pos hc, if_pos hc]
    have hind : starRingEnd ℂ (if x ^ (1 / 5 : ℝ) <
        ((rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℕ) : ℝ) then (1 : ℂ) else 0) =
        (if x ^ (1 / 5 : ℝ) < ((rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℕ) : ℝ)
          then (1 : ℂ) else 0) := by
      split_ifs <;> simp
    rw [map_mul, map_mul, map_mul, hind, conj_cpow_vI m hm v, map_intCast]
  · rw [if_neg hc, if_neg hc, map_zero]

theorem admsize : AdmSize := by
  intro x κ M α ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg, hα⟩
  have hM0 : 0 ≤ M := by linarith
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · by_contra hcon
    apply hm
    rw [hα m, if_neg]
    intro hc
    exact hcon ⟨by linarith [hc.1], by linarith [hc.2]⟩
  · rw [hα m]
    split_ifs with hc h1
    · have hpos : (0 : ℝ) < (m : ℝ) := by linarith [hc.1]
      have hm' : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
      have hn1 : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [hm', norm_cpow_eq_rpow_re_of_pos hpos]; simp
      have hmu : ‖((ArithmeticFunction.moebius
          (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      rw [norm_mul, norm_mul, norm_mul, hn1, norm_one, mul_one, one_mul]
      calc ‖g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat)‖ *
            ‖((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖
          ≤ 1 * 1 := mul_le_mul (hg _) hmu (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · simp
    · simp

theorem nbedef : NbeDef := fun _ _ _ _ _ => rfl

lemma mem_range_of (M : ℝ) (m0 : ℕ) (h1 : 1 ≤ m0) (h2 : (m0 : ℝ) ≤ 2 * M) :
    m0 ∈ Finset.Icc 1 ⌊2 * M⌋₊ :=
  Finset.mem_Icc.mpr ⟨h1, (Nat.le_floor_iff' (by omega)).mpr h2⟩

theorem malone : MalOne := by
  intro M q s0 m0 χ c t h1 h2 hd hc
  unfold Mal ArcsMV.dpoly
  congr 1
  rw [Finset.sum_eq_single m0]
  · simp [hd, hc]
  · intro b _ hb
    have : ((b : ℤ) = (m0 : ℤ)) = False := by
      apply propext; constructor
      · intro h; exact hb (by exact_mod_cast h)
      · intro h; exact h.elim
    simp [this]
  · intro h; exact absurd (mem_range_of M m0 h1 h2) h

theorem maloff : MalOff := by
  intro M q s0 m0 χ c t hd
  unfold Mal ArcsMV.dpoly
  rw [Finset.sum_eq_zero, mul_zero]
  intro b _
  by_cases hb : s0 ∣ b ∧ (b / s0).Coprime q
  · have hne : (b : ℤ) ≠ (m0 : ℤ) := by
      intro h
      have : b = m0 := by exact_mod_cast h
      exact hd (this ▸ hb.1)
    simp [hb, hne]
  · simp [hb]

theorem nbeone : NbeOne := by
  intro N q k0 χ c t h1 h2
  unfold Nbe ArcsMV.dpoly
  congr 1
  rw [Finset.sum_eq_single k0]
  · simp
  · intro b _ hb
    have hne : (b : ℤ) ≠ (k0 : ℤ) := by
      intro h; exact hb (by exact_mod_cast h)
    simp [hne]
  · intro h; exact absurd (mem_range_of N k0 h1 h2) h

theorem malbig : MalBig := by
  intro M q s0 χ α t hs
  unfold Mal ArcsMV.dpoly
  rw [Finset.sum_eq_zero, mul_zero]
  intro n hn
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hle : (n : ℝ) ≤ 2 * M := (Nat.le_floor_iff' (by omega)).mp hn2
  have hns : n < s0 := by
    have : (n : ℝ) < (s0 : ℝ) := lt_of_le_of_lt hle hs
    exact_mod_cast this
  have hnd : ¬ s0 ∣ n := fun h => absurd (Nat.le_of_dvd (by omega) h) (not_le.mpr hns)
  simp [hnd]

theorem maltriv : MalTriv := by
  intro M χ α t
  unfold Mal
  congr 2
  funext m
  have hχ : ∀ z : ZMod 1, χ z = 1 := fun z => by
    rw [Subsingleton.elim z 1, map_one]
  simp [hχ]

theorem pins : Pins :=
  ⟨srprod, roughr, smooths, atzero, values, admconj, admsize, nbedef, malone, maloff, nbeone, malbig,
    maltriv⟩

end PinsProof759
