import MertensFactorialDefs

/-! Proof of the frozen `MertensV3.FactorialBounds` (node n7) from `CorePins` (node n3).
Upper: `n! ≤ n^n`. Lower: `n^n / n! ≤ exp n`. Both from Mathlib; no Stirling. -/

namespace MertensV3

theorem factorialBounds_of (h3 : CorePins) : FactorialBounds := by
  refine ⟨h3, fun n hn => ?_⟩
  have ha : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  -- upper: log n! ≤ n log n
  have hU : Real.log (Nat.factorial n : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow n)
  -- lower: n log n - log n! ≤ n
  have hL : (n : ℝ) * Real.log n - Real.log (Nat.factorial n : ℝ) ≤ n := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) ha.le n
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h'
    exact h'
  have e : Real.log (Nat.factorial n : ℝ) / n - Real.log n
      = (Real.log (Nat.factorial n : ℝ) - n * Real.log n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_one ha, abs_le]
  constructor <;> linarith

end MertensV3
