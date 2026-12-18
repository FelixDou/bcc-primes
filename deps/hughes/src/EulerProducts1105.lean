import EulerFinite1105

namespace EulerProducts1105

open Finset Cof2Plan

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem quotient_primeFactors (s : ℝ) (r p : ℕ) (hr : r ≠ 0)
    (hrP : r ∣ primorial ⌊s⌋₊) :
    p ∈ (primorial ⌊s⌋₊ / r).primeFactors ↔ Nat.Prime p ∧ p ≤ ⌊s⌋₊ ∧ ¬ p ∣ r := by
  let P := primorial ⌊s⌋₊
  let q := P / r
  have hfactor : r * q = P := Nat.mul_div_cancel' hrP
  have hq : q ≠ 0 := by
    intro h
    have h0 := primorial_ne_zero ⌊s⌋₊
    rw [h, mul_zero] at hfactor
    exact h0 hfactor.symm
  have hcop : Nat.Coprime r q := Nat.coprime_of_squarefree_mul (hfactor ▸ squarefree_primorial ⌊s⌋₊)
  constructor
  · intro hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hpP : p ∣ P := hpq.trans (by rw [← hfactor]; exact dvd_mul_left q r)
    refine ⟨hpprime, hpprime.dvd_primorial_iff.mp hpP, ?_⟩
    intro hpr
    exact (hpprime.coprime_iff_not_dvd.mp (hcop.of_dvd_left hpr)) hpq
  · rintro ⟨hpprime, hps, hpr⟩
    have hpP : p ∣ P := hpprime.dvd_primorial_iff.mpr hps
    rw [← hfactor] at hpP
    have hpq : p ∣ q := (hpprime.dvd_mul.mp hpP).resolve_left hpr
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpq, hq⟩

theorem cutoff_primes (s : ℝ) : (primorial ⌊s⌋₊).primeFactors = (Icc 1 ⌊s⌋₊).filter Nat.Prime := by
  rw [primeFactors_primorial]
  ext p
  simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
  constructor
  · intro h
    exact ⟨⟨h.2.one_le, h.1⟩, h.2⟩
  · intro h
    exact ⟨h.1.2, h.2⟩

theorem conductor_bound (M N r : ℕ) (hr : Squarefree r) :
    |(if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0) *
        (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1))| ≤
      (r.divisors.card : ℝ) / (r.totient : ℝ) := by
  classical
  have hprod0 : 0 ≤ ∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hcard : (∏ p ∈ r.primeFactors, (2 : ℝ)) = (r.divisors.card : ℝ) := by
    have hz := (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℝ)).prodPrimeFactors_one_add_of_squarefree hr
    calc
      _ = ∏ p ∈ r.primeFactors, (1 + ((ArithmeticFunction.zeta p : ℕ) : ℝ)) := by
        apply prod_congr rfl
        intro p hp
        rw [ArithmeticFunction.zeta_apply_ne (Nat.prime_of_mem_primeFactors hp).ne_zero]
        norm_num
      _ = ∑ d ∈ r.divisors, ((ArithmeticFunction.zeta d : ℕ) : ℝ) := hz
      _ = ∑ _d ∈ r.divisors, (1 : ℝ) := by
        apply sum_congr rfl
        intro d hd
        rw [ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']
        norm_num
      _ = _ := by simp
  have hprod : (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤ (r.divisors.card : ℝ) := by
    rw [← hcard]
    apply prod_le_prod₀
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr
      linarith
  split_ifs
  · rw [abs_mul, abs_of_nonneg hprod0, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ (r.totient : ℝ) from Nat.cast_nonneg _)]
    have hmu : |mu r| ≤ 1 := by dsimp [mu]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
    calc
      _ ≤ (1 / (r.totient : ℝ)) * (r.divisors.card : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right hmu (Nat.cast_nonneg _)) hprod hprod0 (by positivity)
      _ = _ := by ring
  · simp only [zero_mul, abs_zero]
    positivity

theorem normalized_identity (s : ℝ) (M N r : ℕ) (hr : r ≠ 0)
    (hrP : r ∣ primorial ⌊s⌋₊) :
    Rough.cZ s * (∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
      (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)) =
      ((if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0) *
        (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1))) *
      ∏ p ∈ (primorial ⌊s⌋₊ / r).primeFactors,
        (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
          else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) := by
  classical
  let P := primorial ⌊s⌋₊
  let q := P / r
  have hfactor : r * q = P := Nat.mul_div_cancel' hrP
  have hq : q ≠ 0 := by
    intro h
    have h0 := primorial_ne_zero ⌊s⌋₊
    rw [h, mul_zero] at hfactor
    exact h0 hfactor.symm
  have hcop : Nat.Coprime r q := Nat.coprime_of_squarefree_mul (hfactor ▸ squarefree_primorial ⌊s⌋₊)
  have hcZ : Rough.cZ s = (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
      ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Rough.cZ, ← cutoff_primes]
    change (∏ p ∈ P.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) = _
    rw [← hfactor, Nat.primeFactors_mul hr hq,
      prod_union hcop.disjoint_primeFactors]
  rw [EulerFinite1105.primorial_divisor_identity s M N r hr hrP, hcZ]
  have hlocal : ∀ p ∈ q.primeFactors,
      ((p : ℝ) / ((p : ℝ) - 1)) *
        (1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0)) =
      (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
        else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    simp only [hpprime.coprime_iff_not_dvd]
    by_cases hM : p ∣ M <;> by_cases hN : p ∣ N <;> simp only [hM, hN, not_true_eq_false,
      not_false_eq_true, false_and, true_and, true_or, false_or, if_true, if_false, add_zero, mul_one]
    simp [mu, ArithmeticFunction.moebius_apply_prime hpprime, Nat.totient_prime hpprime,
      Nat.cast_sub hpprime.one_le]
    field_simp
    ring
  rw [show (∏ p ∈ q.primeFactors, (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
      else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)) =
      (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) *
        (1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0))) from
        prod_congr rfl (fun p hp => (hlocal p hp).symm), prod_mul_distrib]
  ring

theorem normalized_product_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (M N : ℕ) (hM : M ≠ 0) (hN : N ≠ 0) :
    (0 ≤ ∏ p ∈ s, (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
      else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)) ∧
    (∏ p ∈ s, (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
      else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)) ≤
      (∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
        ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)) := by
  classical
  let F : ℕ → ℝ := fun p => if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
    else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2
  let G : ℕ → ℝ := fun p => if p ∣ M then (p : ℝ) / ((p : ℝ) - 1) else 1
  let J : ℕ → ℝ := fun p => if p ∣ N then (1 + 3 / (p : ℝ)) else 1
  have hlocal : ∀ p ∈ s, 0 ≤ F p ∧ F p ≤ G p * J p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hfrac : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      apply (le_div_iff₀ hp1).mpr
      linarith
    have hrat : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 3 / (p : ℝ) := by
      apply (div_le_iff₀ hp1).mpr
      field_simp
      nlinarith
    by_cases hpM : p ∣ M <;> by_cases hpN : p ∣ N
    · simp only [F, G, J, hpM, hpN, true_or, if_true]
      have hJ : (1 : ℝ) ≤ 1 + 3 / (p : ℝ) := by
        have h : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
        linarith
      exact ⟨by positivity, le_mul_of_one_le_right (by positivity) hJ⟩
    · simp only [F, G, J, hpM, hpN, true_or, if_true, if_false, mul_one]
      exact ⟨by positivity, le_rfl⟩
    · simp only [F, G, J, hpM, hpN, false_or, if_true, if_false, one_mul]
      exact ⟨by positivity, hrat⟩
    · simp only [F, G, J, hpM, hpN, or_self, if_false, one_mul]
      constructor
      · positivity
      · apply (div_le_one (by positivity : (0 : ℝ) < ((p : ℝ) - 1) ^ 2)).mpr
        nlinarith
  have hG : (∏ p ∈ s, G p) ≤ ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    change (∏ p ∈ s, if p ∣ M then (p : ℝ) / ((p : ℝ) - 1) else 1) ≤ _
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨hs p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hM⟩
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p (mem_filter.mp hp).1).two_le
      exact div_nonneg (Nat.cast_nonneg p) (by linarith)
    · intro p hp hpnot
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      apply (le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr
      linarith
  have hJ : (∏ p ∈ s, J p) ≤ ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)) := by
    change (∏ p ∈ s, if p ∣ N then (1 + 3 / (p : ℝ)) else 1) ≤ _
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨hs p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hN⟩
    · intro p hp
      positivity
    · intro p hp hpnot
      have h : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
      linarith
  refine ⟨prod_nonneg (fun p hp => (hlocal p hp).1), ?_⟩
  calc
    (∏ p ∈ s, F p) ≤ ∏ p ∈ s, G p * J p :=
      prod_le_prod₀ (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)
    _ = (∏ p ∈ s, G p) * ∏ p ∈ s, J p := prod_mul_distrib
    _ ≤ _ := by
      apply mul_le_mul hG hJ
      · apply prod_nonneg
        intro p hp
        dsimp [J]
        split_ifs <;> positivity
      · apply prod_nonneg
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (Nat.cast_nonneg p) (by linarith)

end EulerProducts1105
