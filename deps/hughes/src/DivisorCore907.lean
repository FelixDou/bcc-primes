import TypeIPlan

namespace Conductor907
open Classical Finset TypeI
noncomputable section

theorem tau_succ (k n : ℕ) : tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := by
  simp only [tau, pow_succ, ArithmeticFunction.mul_zeta_apply]

theorem tau_two (n : ℕ) : tau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, tau_succ]
  have h : ∀ d ∈ n.divisors, tau 1 d = 1 := by
    intro d hd
    simp [tau, ArithmeticFunction.zeta_apply_ne (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd))]
  simp [sum_congr rfl h]

theorem tau_le_divisor_pow (k n : ℕ) (hn : n ≠ 0) :
    tau k n ≤ n.divisors.card ^ k := by
  induction k generalizing n with
  | zero => simp [tau, ArithmeticFunction.one_apply]; split_ifs <;> simp_all
  | succ k ih =>
    rw [tau_succ]
    calc
      _ ≤ ∑ d ∈ n.divisors, n.divisors.card ^ k := by
        apply sum_le_sum
        intro d hd
        have hd0 := Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)
        have hdk := ih d hd0
        exact hdk.trans (Nat.pow_le_pow_left (card_le_card
          (Nat.divisors_subset_of_dvd hn (Nat.mem_divisors.mp hd).1)) k)
      _ = n.divisors.card ^ (k + 1) := by simp [pow_succ, mul_comm]

theorem tau_prime_pow (k p e : ℕ) (hp : p.Prime) :
    tau (k + 1) (p ^ e) = Nat.multichoose (k + 1) e := by
  induction k generalizing e with
  | zero => simp [tau, ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [tau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    have he : k + 1 + 1 + e - 1 = e + (k + 1) := by omega
    rw [he]
    exact Nat.choose_symm_of_eq_add (by omega)

theorem power_step (e m : ℕ) :
    (e + 2) ^ m * (e + 1) ≤ (e + 2 ^ m) * (e + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hc : (e + 2 ^ m) * (e + 2) ≤ (e + 2 ^ (m + 1)) * (e + 1) := by
      rw [pow_succ]
      nlinarith
    calc
      (e + 2) ^ (m + 1) * (e + 1) = ((e + 2) ^ m * (e + 1)) * (e + 2) := by ring
      _ ≤ ((e + 2 ^ m) * (e + 1) ^ m) * (e + 2) := Nat.mul_le_mul_right _ ih
      _ = ((e + 2 ^ m) * (e + 2)) * (e + 1) ^ m := by ring
      _ ≤ ((e + 2 ^ (m + 1)) * (e + 1)) * (e + 1) ^ m := Nat.mul_le_mul_right _ hc
      _ = (e + 2 ^ (m + 1)) * (e + 1) ^ (m + 1) := by ring

theorem multichoose_step (r e : ℕ) (hr : 1 ≤ r) :
    Nat.multichoose r (e + 1) * (e + 1) =
      (r + e) * Nat.multichoose r e := by
  simp only [Nat.multichoose_eq]
  have h := Nat.add_one_mul_choose_eq (r + e - 1) e
  have ha : r + e - 1 + 1 = r + e := by omega
  have hb : r + (e + 1) - 1 = r + e := by omega
  rw [ha] at h
  rw [hb]
  exact h.symm

theorem divisor_power_prime_bound (m e : ℕ) :
    (e + 1) ^ m ≤ Nat.multichoose (2 ^ m) e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h0 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hs := multichoose_step (2 ^ m) e h0
    have h := (power_step e m).trans (Nat.mul_le_mul_left (e + 2 ^ m) ih)
    rw [Nat.add_comm e (2 ^ m), ← hs] at h
    simpa [Nat.add_assoc] using h

theorem divisor_power_le_tau (m n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ m ≤ tau (2 ^ m) n := by
  have ht (k : ℕ) : tau k n = n.factorization.prod (fun p e => tau k (p ^ e)) := by
    exact ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.zeta ^ k) (ArithmeticFunction.isMultiplicative_zeta.pow) hn
  rw [← tau_two, ht, ht, Finsupp.prod, Finsupp.prod, ← prod_pow]
  apply prod_le_prod
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  have h2 : tau 2 (p ^ n.factorization p) = n.factorization p + 1 := by
    simpa using tau_prime_pow 1 p (n.factorization p) hprime
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ m ≠ 0)
  rw [h2, hk, tau_prime_pow]
  change (n.factorization p + 1) ^ m ≤ Nat.multichoose k.succ _
  rw [← hk]
  exact divisor_power_prime_bound m _
  exact hprime

theorem le_totient_mul_divisor_card (n : ℕ) (hn : n ≠ 0) :
    n ≤ n.totient * n.divisors.card := by
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = n.totient * n.divisors.card := by simp [mul_comm]

end
end Conductor907
