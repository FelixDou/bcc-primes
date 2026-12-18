import TotientBridge890

namespace Price890

lemma totient_square_bounds (n : ℕ) :
    (Odd n → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => norm_num
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_eq_add_one, Nat.totient_prime_pow_succ hp]
      have hx : 1 ≤ p ^ k := one_le_pow₀ hp.one_lt.le
      have hxx : p ^ k ≤ (p ^ k) ^ 2 := by
        calc
          p ^ k = p ^ k * 1 := by simp
          _ ≤ p ^ k * p ^ k := Nat.mul_le_mul_left _ hx
          _ = _ := by rw [pow_two]
      by_cases hp2 : p = 2
      · subst p
        constructor
        · intro ho
          have ho2 := (Nat.odd_pow_iff (by omega : k + 1 ≠ 0)).mp ho
          norm_num at ho2
        · simp only [Nat.reduceSub, mul_one, pow_succ]
          nlinarith [hxx]
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpp : p ≤ (p - 1) ^ 2 := by
          calc
            p ≤ 2 * (p - 1) := by omega
            _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
            _ = _ := by rw [pow_two]
        have hb : p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2 := by
          calc
            p ^ (k + 1) = p ^ k * p := by rw [pow_succ]
            _ ≤ p ^ k * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hpp
            _ ≤ (p ^ k) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul_right _ hxx
            _ = _ := by rw [mul_pow]
        exact ⟨fun _ => hb, by omega⟩
  | coprime a b ha hb hab hia hib =>
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · intro ho
      exact Nat.mul_le_mul (hia.1 (Nat.odd_mul.mp ho).1) (hib.1 (Nat.odd_mul.mp ho).2)
    · have hoe : Odd a ∨ Odd b := by
        by_contra h
        push_neg at h
        have hda : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h.1)
        have hdb : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h.2)
        have hd : 2 ∣ 1 := by simpa [hab.gcd_eq_one] using Nat.dvd_gcd hda hdb
        norm_num at hd
      rcases hoe with hoa | hob
      · have h := Nat.mul_le_mul (hia.1 hoa) hib.2
        nlinarith
      · have h := Nat.mul_le_mul hia.2 (hib.1 hob)
        nlinarith

lemma totient_square_lower (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2

end Price890
