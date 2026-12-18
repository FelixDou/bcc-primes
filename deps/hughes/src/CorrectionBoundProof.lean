import MertensCorrectionBoundDefs

/-! Proof of the frozen `MertensV3.CorrectionBound` (node n19) from `CorrectionPins` (node n16).
Telescoping against g(t) = (log t + 2) / t: for real a ≥ 1,
 log (a+1) / ((a+1) a) ≤ g(a) - g(a+1),
so by induction primeCorrection n + g(n) ≤ 2 for n ≥ 1. -/

namespace MertensV3

open Finset

/-- One telescoping step, for real `a ≥ 1`. -/
lemma telescope_step (a : ℝ) (ha : 1 ≤ a) :
    Real.log (a + 1) / ((a + 1) * (a + 1 - 1)) ≤
      (Real.log a + 2) / a - (Real.log (a + 1) + 2) / (a + 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  -- d = log (a+1) - log a satisfies 0 ≤ d and a * d ≤ 1
  have hd : Real.log (a + 1) - Real.log a ≤ 1 / a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (a + 1) / a by positivity)
    rw [Real.log_div ha1.ne' ha0.ne'] at h
    have e : (a + 1) / a - 1 = 1 / a := by field_simp; ring
    linarith
  have hd' : a * (Real.log (a + 1) - Real.log a) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hd ha0.le
    rwa [mul_one_div_cancel ha0.ne'] at h
  have hd0 : 0 ≤ Real.log (a + 1) - Real.log a := by
    have := Real.log_le_log ha0 (by linarith : a ≤ a + 1)
    linarith
  have e : (Real.log a + 2) / a - (Real.log (a + 1) + 2) / (a + 1)
      - Real.log (a + 1) / ((a + 1) * (a + 1 - 1))
      = (2 - (a + 1) * (Real.log (a + 1) - Real.log a)) / (a * (a + 1)) := by
    have : a + 1 - 1 = a := by ring
    rw [this]
    field_simp
    ring
  have hnum : 0 ≤ 2 - (a + 1) * (Real.log (a + 1) - Real.log a) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha) hd0]
  have : 0 ≤ (2 - (a + 1) * (Real.log (a + 1) - Real.log a)) / (a * (a + 1)) :=
    div_nonneg hnum (by positivity)
  linarith

/-- Adding `n + 1` to the index set adds at most one nonnegative term. -/
lemma primeCorrection_succ_le (n : ℕ) :
    primeCorrection (n + 1) ≤ primeCorrection n +
      Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) := by
  have hterm : 0 ≤ Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    apply div_nonneg (Real.log_nonneg (by linarith))
    have : (n : ℝ) + 1 - 1 = n := by ring
    rw [this]
    positivity
  unfold primeCorrection
  rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, Finset.range_add_one,
    Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]
    push_cast
    linarith
  · linarith

lemma primeCorrection_add_g_le (n : ℕ) (hn : 1 ≤ n) :
    primeCorrection n + (Real.log n + 2) / n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [primeCorrection, Nat.primesLE_one]
  | succ m hm ih =>
    have h1 := primeCorrection_succ_le m
    have h2 := telescope_step (m : ℝ) (by exact_mod_cast hm)
    push_cast
    linarith

theorem correctionBound_of (h16 : CorrectionPins) : CorrectionBound := by
  refine ⟨h16, fun n => ⟨?_, ?_⟩⟩
  · unfold primeCorrection
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [primeCorrection, Nat.primesLE_zero]
    · have h := primeCorrection_add_g_le n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hg : 0 ≤ (Real.log n + 2) / n :=
        div_nonneg (by linarith [Real.log_nonneg hn']) (by linarith)
      linarith

end MertensV3
