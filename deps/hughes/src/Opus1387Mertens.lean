import SqTwistPlan

/-!
# `SqTwistPlan.MertensLam` (node n20 of SqTwist), from Mathlib only

For natural `N ≥ 1`, with `S(N) = ∑_{n ≤ N} Λ(n)/n` and `ψ(N) = ∑_{n ≤ N} Λ(n)`:
* `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋` (`Λ * ζ = log` and `∑_{n ≤ N} (f * ζ)(n) = ∑_{n ≤ N} f(n) ⌊N/n⌋`);
* `N/n − 1 < ⌊N/n⌋ ≤ N/n`, so `N S(N) − ψ(N) ≤ log N! ≤ N S(N)`;
* `N log N − N ≤ log N! ≤ N log N` and `ψ(N) ≤ (log 4 + 4) N` (Mathlib's Chebyshev bound),
so `log N − 1 ≤ S(N) ≤ log N + log 4 + 4`. For real `x ≥ 1` and `N = ⌊x⌋₊ ≥ 1`,
`log N ≤ log x ≤ log 2 + log N`, so `|S(N) − log x| ≤ 6`.
-/

namespace Opus1387M

open Finset ArithmeticFunction

/-- `log N! = ∑_{0 < n ≤ N} Λ(n) ⌊N/n⌋`. -/
lemma log_factorial_eq (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N / n : ℕ) : ℝ) := by
  rw [← Real.sum_log_eq_log_factorial, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  simp [ArithmeticFunction.log_apply]

/-- `log N! ≤ N log N`. -/
lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [← Real.log_pow]
  exact Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow N)

/-- `N log N − N ≤ log N!` for `N ≥ 1`. -/
lemma log_factorial_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  have ha : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ)) ha.le N
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h'
  linarith

/-- The two sides of the sandwich: `N S(N) − ψ(N) ≤ log N! ≤ N S(N)`. -/
lemma sandwich (N : ℕ) :
    (N : ℝ) * (∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ)) - ∑ n ∈ Ioc 0 N, vonMangoldt n ≤
        Real.log (N.factorial : ℝ) ∧
      Real.log (N.factorial : ℝ) ≤ (N : ℝ) * ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) := by
  have hI : Icc 1 N = Ioc 0 N := by
    ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [log_factorial_eq, hI, mul_sum, ← sum_sub_distrib]
  constructor
  · apply sum_le_sum
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hL : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    -- N/n − 1 ≤ ⌊N/n⌋
    have hdiv : N < (N / n + 1) * n := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hn0
    have hr : (N : ℝ) < ((N / n : ℕ) + 1 : ℝ) * n := by exact_mod_cast hdiv
    have hr' : (N : ℝ) / n ≤ (N / n : ℕ) + 1 := ((div_lt_iff₀ hnR).2 hr).le
    have e : (N : ℝ) * (vonMangoldt n / n) - vonMangoldt n = vonMangoldt n * ((N : ℝ) / n - 1) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hL
  · apply sum_le_sum
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hL : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hle : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
    have e : (N : ℝ) * (vonMangoldt n / n) = vonMangoldt n * ((N : ℝ) / n) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hle hL

/-- `log N − 1 ≤ S(N) ≤ log N + log 4 + 4` for natural `N ≥ 1`. -/
lemma nat_bounds (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) ∧
      ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) ≤ Real.log N + (Real.log 4 + 4) := by
  have ha : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := sandwich N
  have hU := log_factorial_le N
  have hL := log_factorial_ge N hN
  have hpsi : ∑ n ∈ Ioc 0 N, vonMangoldt n ≤ (Real.log 4 + 4) * N := by
    have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) ha.le
    simpa [Chebyshev.psi, Nat.floor_natCast] using h
  set S := ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) with hS
  constructor
  · -- N (log N − 1) ≤ log N! ≤ N S
    have : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * S := by nlinarith
    exact le_of_mul_le_mul_left this ha
  · -- N S ≤ log N! + ψ(N) ≤ N log N + (log 4 + 4) N
    have : (N : ℝ) * S ≤ (N : ℝ) * (Real.log N + (Real.log 4 + 4)) := by nlinarith
    exact le_of_mul_le_mul_left this ha

/-- The frozen statement, with `C = 6`. -/
theorem mertensLam : SqTwistPlan.MertensLam := by
  refine ⟨6, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  set N := ⌊x⌋₊ with hN
  have ha : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hlo, hhi⟩ := nat_bounds N hN1
  have hlog1 : Real.log N ≤ Real.log x := Real.log_le_log ha hnx
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl4 : Real.log 4 < 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  rw [abs_le]
  constructor <;> linarith

end Opus1387M
