import H613VCheb

/-!
unit prototype, module 2: one interval `(n, 4n]`.

For every natural `n ≥ 3794948`,
 `(log 2 / 4) / log (4n) ≤ ∑_{p prime, n < p ≤ 4n} 1/p`.

Proof: `θ(4n) - θ(n) = ∑_{n<p≤4n} log p ≤ 4n log(4n) ∑_{n<p≤4n} 1/p`, and the left side is
at least `n log 2` by `cheb_diff`.
-/

namespace HeadBand613

open Real

/-- `θ(4n) - θ(n)` is the sum of `log p` over the primes in `(n, 4n]`. -/
lemma theta_sub_eq (n : ℕ) :
    Chebyshev.theta ((4 * n : ℕ) : ℝ) - Chebyshev.theta n =
      ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) (by omega : n ≤ 4 * n)]
  ring

/-- Termwise `log p ≤ 4n log(4n) / p` on `(n, 4n]`. -/
lemma sum_log_le (n : ℕ) :
    ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, Real.log p ≤
      (4 * n * Real.log (4 * n)) *
        ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨_, hp4⟩, hprime⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  have hpn : (p : ℝ) ≤ 4 * n := by exact_mod_cast hp4
  rw [mul_one_div, le_div_iff₀ hp0]
  have hlogp : Real.log p ≤ Real.log (4 * n) := Real.log_le_log hp0 hpn
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  nlinarith

/-- One interval: `(log 2 / 4) / log (4n) ≤ ∑_{p prime, n < p ≤ 4n} 1/p` for `n ≥ 3794948`. -/
theorem interval_recip (n : ℕ) (hn : 3794948 ≤ n) :
    Real.log 2 / 4 / Real.log (4 * n) ≤
      ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p := by
  have h1 := cheb_diff n hn
  rw [theta_sub_eq] at h1
  have h2 := sum_log_le n
  have hn0 : (0 : ℝ) < n := by
    have : (3794948 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 < Real.log (4 * n) := Real.log_pos (by linarith [show (3794948 : ℝ) ≤ n by exact_mod_cast hn])
  set S := ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p
  rw [div_div, div_le_iff₀ (by positivity)]
  have h3 : (n : ℝ) * Real.log 2 ≤ n * (S * (4 * Real.log (4 * n))) := by nlinarith
  exact le_of_mul_le_mul_left h3 hn0

end HeadBand613
