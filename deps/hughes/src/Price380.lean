import MertensLegendreDefs

open Finset

namespace MertensV3

lemma exponent_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hterm : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have hdiv : n < (n / p + 1) * p := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hdiv
  have hr' : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hpR).2 hr
  have ht : ((n / p : ℕ) : ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hterm
  linarith

lemma exponent_upper (n p : ℕ) (hp : p.Prime) :
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  calc
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hp n
    _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [hcast]

example : Real.log (Nat.factorial 0 : ℝ) = 0 := by simp
example : Real.log (Nat.factorial 1 : ℝ) = 0 := by simp

end MertensV3
