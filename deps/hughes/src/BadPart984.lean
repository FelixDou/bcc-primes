import TypeIAssemblyDefs972
noncomputable section
open Classical Finset CofTypeI959
namespace CofBadPart984

theorem nonzero (B y : ℕ) : badPart B y ≠ 0 := by
  unfold badPart
  exact prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem valuation (B y p : ℕ) : (badPart B y).factorization p =
    if p ∈ B.primeFactors then y.factorization p else 0 := by
  unfold badPart
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  calc
    _ = ∑ q ∈ B.primeFactors, if q = p then y.factorization p else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
      by_cases hqp : q = p
      · subst q; simp
      · simp [hqp, Ne.symm hqp]
    _ = _ := by simp

theorem divides (B y : ℕ) (hy : y ≠ 0) : badPart B y ∣ y := by
  apply (Nat.factorization_le_iff_dvd (nonzero B y) hy).mp
  intro p
  rw [valuation]
  split_ifs <;> omega

theorem supported (B y : ℕ) (_hB : B ≠ 0) : supportedOn B (badPart B y) := by
  refine ⟨Nat.one_le_iff_ne_zero.mpr (nonzero B y), ?_⟩
  intro p hp
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ badPart B y := Nat.dvd_of_mem_primeFactors hp
  have hval := hpp.factorization_pos_of_dvd (nonzero B y) hpd
  rw [valuation] at hval
  have hpB : p ∈ B.primeFactors := by split_ifs at hval <;> omega
  exact Nat.dvd_of_mem_primeFactors hpB

theorem inverse (B u z : ℕ) (hB : B ≠ 0) (hu : supportedOn B u)
    (hz : z ≠ 0) (hc : Nat.Coprime z B) : badPart B (u*z) = u := by
  have hu0 : u ≠ 0 := by have hh := hu.1; omega
  apply Nat.eq_of_factorization_eq (nonzero _ _) hu0
  intro p
  rw [valuation]
  by_cases hp : p ∈ B.primeFactors
  · rw [ite_eq_left hp, Nat.factorization_mul hu0 hz, Finsupp.add_apply]
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ B := Nat.dvd_of_mem_primeFactors hp
    have hnot : ¬ p ∣ z := by
      intro hdz
      have hd : p ∣ Nat.gcd z B := Nat.dvd_gcd hdz hpd
      rw [hc.gcd_eq_one] at hd
      exact hpp.not_dvd_one hd
    rw [Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  · rw [ite_eq_right hp]
    symm
    apply (Nat.factorization_eq_zero_iff u p).mpr
    by_cases hpp : Nat.Prime p
    · right; left
      intro hpu
      have hpd := hu.2 p (Nat.mem_primeFactors.mpr ⟨hpp,hpu,hu0⟩)
      exact hp (Nat.mem_primeFactors.mpr ⟨hpp,hpd,hB⟩)
    · exact Or.inl hpp

theorem quotient_coprime (B y : ℕ) (hB : B ≠ 0) (hy : y ≠ 0) :
    Nat.Coprime (y / badPart B y) B := by
  have hd := divides B y hy
  have hq : y / badPart B y ≠ 0 := by
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) hd) (Nat.pos_of_ne_zero (nonzero B y))
    omega
  by_contra hn
  obtain ⟨p,hp,hpd,hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hv := hp.factorization_pos_of_dvd hq hpd
  have hpMem : p ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpB,hB⟩
  simp [Nat.factorization_div hd, valuation, hpMem] at hv

theorem decomposition (B y : ℕ) (hB : B ≠ 0) (hy : y ≠ 0) :
    supportedOn B (badPart B y) ∧ 1 ≤ y / badPart B y ∧
      Nat.Coprime (y / badPart B y) B ∧
      badPart B y * (y / badPart B y) = y := by
  have hd := divides B y hy
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) hd) (Nat.pos_of_ne_zero (nonzero B y))
  exact ⟨supported B y hB, hpos, quotient_coprime B y hB hy, Nat.mul_div_cancel' hd⟩

end CofBadPart984
