import CofPins

namespace CofUnique954
open Finset

theorem srUnique : CofPins.SRUnique := by
  intro Z a b ha hb
  -- `a ≠ 0`: some prime exceeds `Z`
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (⌈Z⌉₊ + 1)
    have h1 := ha p hp2 (dvd_zero p)
    have h2 : (⌈Z⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    have h3 := Nat.le_ceil Z
    linarith
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · -- `b = 0`: every prime exceeds `Z`, so `a = 1`
    have ha1 : a = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hne
      have h1 := ha p hp hpa
      have h2 := hb p hp (dvd_zero p)
      linarith
    subst ha1
    simp [ArcsAL.sPart, ArcsAL.rPart]
  have hb0' : b ≠ 0 := hb0.ne'
  have hab : a * b ≠ 0 := mul_ne_zero ha0 hb0'
  have hs : ArcsAL.sPart Z (a * b) = a := by
    unfold ArcsAL.sPart
    have hset : (a * b).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z) = a.primeFactors := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hp, hpab, -⟩, hpZ⟩
        refine ⟨hp, ?_, ha0⟩
        rcases (Nat.Prime.dvd_mul hp).1 hpab with h | h
        · exact h
        · exact absurd (hb p hp h) (not_lt.2 hpZ)
      · rintro ⟨hp, hpa, -⟩
        exact ⟨⟨hp, dvd_mul_of_dvd_left hpa b, hab⟩, ha p hp hpa⟩
    rw [hset]
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization ha0]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpb : ¬ p ∣ b := fun h => by
      have h1 := hb p hpp h
      have h2 := ha p hpp (Nat.dvd_of_mem_primeFactors hp)
      linarith
    rw [Nat.factorization_mul ha0 hb0', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  refine ⟨hs, ?_⟩
  unfold ArcsAL.rPart
  rw [hs]
  exact Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero ha0)


end CofUnique954
