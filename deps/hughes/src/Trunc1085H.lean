import Trunc1085G

/-!
# unit, part H: the master summation bound and the bound on `𝔉` along `n ∈ (x, 2x]`.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

open Classical in
theorem master {x : ℝ} (Z E : ℝ) (hZ : 2 ≤ Z) (hE : 0 < E) (coef : ℕ → ℝ) (F : ℕ → ℂ) (B BF : ℝ)
    (hB : 0 ≤ B) (hBF : 0 ≤ BF)
    (hcoef : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, |coef n| ≤ B * ∑ d ∈ n.divisors, gS Z E d)
    (hF : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ‖F n‖ ≤ BF) :
    ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((coef n : ℝ) : ℂ) * F n‖ ≤
      B * BF * (((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ))) *
        (E ^ (-(1 / Real.log Z)) * ∏ p ∈ Pr Z, (1 + Real.exp 1 / p)) := by
  set N := ⌊2 * x⌋₊
  have hG : ∀ n : ℕ, 0 ≤ ∑ d ∈ n.divisors, gS Z E d :=
    fun n => Finset.sum_nonneg fun d _ => gS_nonneg _ _ _
  have hcount := count_bound (InS Z E) N
  have hrank := rankin hZ hE N
  calc ‖∑ n ∈ Ioc ⌊x⌋₊ N, ((coef n : ℝ) : ℂ) * F n‖
      ≤ ∑ n ∈ Ioc ⌊x⌋₊ N, ‖((coef n : ℝ) : ℂ) * F n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ N, B * BF * ∑ d ∈ n.divisors, gS Z E d := by
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |coef n| * ‖F n‖ ≤ (B * ∑ d ∈ n.divisors, gS Z E d) * BF :=
              mul_le_mul (hcoef n hn) (hF n hn) (norm_nonneg _) (mul_nonneg hB (hG n))
          _ = B * BF * ∑ d ∈ n.divisors, gS Z E d := by ring
    _ ≤ ∑ n ∈ Ioc 0 N, B * BF * ∑ d ∈ n.divisors, gS Z E d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn; rw [mem_Ioc] at hn ⊢; omega
        · intro n _ _; exact mul_nonneg (mul_nonneg hB hBF) (hG n)
    _ = B * BF * ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, gS Z E d := by rw [Finset.mul_sum]
    _ ≤ B * BF * ((N : ℝ) * (1 + Real.log N) *
          ∑ e ∈ (Ioc 0 N).filter (InS Z E), (1 : ℝ) / e) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hBF)
        exact hcount
    _ ≤ B * BF * ((N : ℝ) * (1 + Real.log N) *
          (E ^ (-(1 / Real.log Z)) * ∏ p ∈ Pr Z, (1 + Real.exp 1 / p))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hBF)
        apply mul_le_mul_of_nonneg_left hrank
        have : (0 : ℝ) ≤ 1 + Real.log N := by
          rcases Nat.eq_zero_or_pos N with h | h
          · rw [h]; simp
          · have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast h); linarith
        positivity
    _ = _ := by ring

/-- `‖𝔉(𝔞n + ν)‖ ≤ (2 log x / log 2)^K` on `(x, 2x]`, once `x ≥ |ν| + 1` and `x ≥ 2𝔞 + 1`. -/
theorem F_bound {x : ℝ} {fa : ℕ} {ν : ℤ} (hfa : 1 ≤ fa) (X : Data) {ξ γ : ℕ → ℂ}
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1)
    (hx1 : (ν.natAbs : ℝ) + 1 ≤ x) (hx2 : 2 * (fa : ℝ) + 1 ≤ x) (n : ℕ)
    (hn : n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊) :
    ‖TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
      (2 * Real.log x / Real.log 2) ^ X.K := by
  have hx0 : 0 < x := by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith
  have hnx : x < n := Nat.lt_of_floor_lt (mem_Ioc.1 hn).1
  have hn2x : (n : ℝ) ≤ 2 * x := by
    have := (mem_Ioc.1 hn).2
    exact (Nat.le_floor_iff (by linarith)).1 this
  have hνn : ν.natAbs + 1 < n := by
    have : (ν.natAbs : ℝ) + 1 < n := lt_of_le_of_lt hx1 hnx
    exact_mod_cast this
  have hfn : (n : ℤ) ≤ (fa : ℤ) * n := by
    have : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
    nlinarith
  have hpos : (1 : ℤ) ≤ (fa : ℤ) * n + ν := by
    rcases Int.natAbs_eq ν with h | h <;> omega
  set N := ((fa : ℤ) * (n : ℤ) + ν).toNat with hNdef
  have hNz : (N : ℤ) = (fa : ℤ) * n + ν := Int.toNat_of_nonneg (by omega)
  have hN0 : N ≠ 0 := by omega
  have hNr : (N : ℝ) = (fa : ℝ) * n + ν := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hNz
    push_cast at this
    exact this
  have hνx : (ν : ℝ) ≤ x := by
    have h1 : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
      have h0 : ν ≤ ((ν.natAbs : ℕ) : ℤ) := by omega
      have h2 := (Int.cast_le (R := ℝ)).2 h0
      rw [Int.cast_natCast] at h2
      exact h2
    linarith
  have hNle : (N : ℝ) ≤ x * x := by
    rw [hNr]
    have hfa0 : (0 : ℝ) ≤ fa := Nat.cast_nonneg _
    nlinarith
  have hlogN : Real.log N ≤ 2 * Real.log x := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    calc Real.log N ≤ Real.log (x * x) := Real.log_le_log hNpos hNle
      _ = 2 * Real.log x := by rw [Real.log_mul hx0.ne' hx0.ne']; ring
  have hw : (N.primeFactors.card : ℝ) ≤ 2 * Real.log x / Real.log 2 :=
    (card_primeFactors_le_log N hN0).trans
      (div_le_div_of_nonneg_right hlogN (Real.log_pos one_lt_two).le)
  calc ‖TypeI.Fb X (sig ξ) γ N‖ ≤ (N.primeFactors.card : ℝ) ^ X.K := norm_Fb_le X hξ hγ N hN0
    _ ≤ (2 * Real.log x / Real.log 2) ^ X.K := pow_le_pow_left₀ (Nat.cast_nonneg _) hw _

end Trunc1085
