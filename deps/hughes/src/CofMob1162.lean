import ThmCofPlan

namespace CofMob1162

open Finset

theorem prod_primes {f : ℕ → ℂ} (h1 : f 1 = 1) (hm : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : f (∏ p ∈ P, p) = ∏ p ∈ P, f p := by
  induction P using Finset.induction_on with
  | empty => simp [h1]
  | insert a P ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      hm _ _ (Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (hP a (Finset.mem_insert_self a P))
        (hP q (Finset.mem_insert_of_mem hq))).mpr (fun h => ha (h ▸ hq))),
      ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))]

/-- A squarefree `m` whose primes all satisfy `g p = -1` has `g m = μ m`. -/
theorem g_eq_mu {g : ℕ → ℂ} (hg : ThmCof.MultD g) {m : ℕ} (hsq : Squarefree m)
    (hp : ∀ p ∈ m.primeFactors, g p = -1) :
    g m = ((ArithmeticFunction.moebius m : ℤ) : ℂ) := by
  obtain ⟨hg1, hgm, _⟩ := hg
  have hP : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hm : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hμ1 : ((ArithmeticFunction.moebius 1 : ℤ) : ℂ) = 1 := by simp
  have hμm : ∀ a b : ℕ, Nat.Coprime a b →
      ((ArithmeticFunction.moebius (a * b) : ℤ) : ℂ) =
        ((ArithmeticFunction.moebius a : ℤ) : ℂ) * ((ArithmeticFunction.moebius b : ℤ) : ℂ) := by
    intro a b hab
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab]; push_cast; ring
  conv_lhs => rw [← hm]
  conv_rhs => rw [← hm]
  rw [prod_primes hg1 hgm _ hP, prod_primes (f := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) hμ1 hμm _ hP]
  apply Finset.prod_congr rfl
  intro p hpm
  rw [hp p hpm, ArithmeticFunction.moebius_apply_prime (hP p hpm)]
  simp

theorem multMobType : ThmCofPlan.MultMobType := by
  intro x κ g hg hgp
  refine ⟨hg.2.2, hg.2.2, ?_⟩
  intro n hn hsq
  set Z := Real.exp (Real.log x ^ (1 - κ)) with hZ
  have hn0 : n ≠ 0 := by omega
  set S := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z) with hS
  set T := n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z) with hT
  have hs : ArcsAL.sPart Z n = ∏ p ∈ S, p ^ n.factorization p := rfl
  have hsplit : (∏ p ∈ S, p ^ n.factorization p) * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [hS, hT, Finset.prod_filter_mul_prod_filter_not]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rfl
  have hspos : 0 < ∏ p ∈ S, p ^ n.factorization p := by
    apply Finset.prod_pos; intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hr : ArcsAL.rPart Z n = ∏ p ∈ T, p ^ n.factorization p := by
    unfold ArcsAL.rPart
    rw [hs]
    exact Nat.div_eq_of_eq_mul_right hspos hsplit.symm
  have hcop : Nat.Coprime (∏ p ∈ S, p ^ n.factorization p) (∏ p ∈ T, p ^ n.factorization p) := by
    apply Nat.Coprime.prod_left; intro p hp
    apply Nat.Coprime.prod_right; intro q hq
    apply Nat.Coprime.pow
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    rw [Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp'.1) (Nat.prime_of_mem_primeFactors hq'.1)]
    intro hpq; subst hpq; exact hq'.2 hp'.2
  have hgn : g n = g (ArcsAL.sPart Z n) * g (ArcsAL.rPart Z n) := by
    rw [hs, hr]; conv_lhs => rw [← hsplit]
    exact hg.2.1 _ _ hcop
  rw [hgn]
  congr 1
  apply g_eq_mu hg hsq
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  apply hgp p hpp
  have hpd : p ∣ ∏ q ∈ T, q ^ n.factorization q := hr ▸ Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpd
  have hq' := Finset.mem_filter.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
  have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
  subst this
  exact not_le.mp hq'.2

end CofMob1162
