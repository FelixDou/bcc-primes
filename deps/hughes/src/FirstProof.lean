import MertensFactorialDefs
import MertensLegendreDefs
import MertensCorrectionBoundDefs
import MertensFirstDefs

/-! Proof of the frozen `MertensV3.First` (node n10) from the frozen statements
`FactorialBounds` (n7), `LegendreComparison` (n17) and `CorrectionBound` (n19),
with Mathlib's `Chebyshev.theta_le_log4_mul_x`.

For natural n ≥ 1, with F = log n!, A = primeLogSum n, T = primeCorrection n:
 n7: |F/n - log n| ≤ 1, n17: n A - θ n ≤ F ≤ n A + n T, n19: T ≤ 2, θ n ≤ n log 4,
so log n - 3 ≤ A ≤ log n + 1 + log 4. For real x ≥ 2 and n = ⌊x⌋₊ ≥ 2:
primeLogSum x = A and log n ≤ log x ≤ log n + log 2, so
 -(3 + log 2) ≤ primeLogSum x - log x ≤ 1 + log 4,
and C = 4 works because log 2 ≤ 1 and log 4 ≤ 3 (log y ≤ y - 1). -/

namespace MertensV3

theorem first_of (h7 : FactorialBounds) (h17 : LegendreComparison) (h19 : CorrectionBound) :
    First := by
  refine ⟨h7.1, 4, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hA : primeLogSum x = primeLogSum (⌊x⌋₊ : ℝ) := by
    simp only [primeLogSum, Nat.floor_natCast]
  rw [hA]
  set n := ⌊x⌋₊ with hn
  have ha : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  -- the natural-number inputs
  obtain ⟨hLo, hUp⟩ := h17.2 n
  have hF := h7.2 n (by omega)
  have hT := (h19.2 n).2
  have hθ := Chebyshev.theta_le_log4_mul_x ha.le
  -- clear the division in n7
  have e : Real.log (Nat.factorial n : ℝ) / n - Real.log n
      = (Real.log (Nat.factorial n : ℝ) - n * Real.log n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_one ha, abs_le] at hF
  obtain ⟨hF1, hF2⟩ := hF
  -- natural-n bounds, multiplied by n
  have hupper : (n : ℝ) * (primeLogSum n - Real.log n) ≤ (n : ℝ) * (1 + Real.log 4) := by
    nlinarith
  have hlower : (n : ℝ) * (-3) ≤ (n : ℝ) * (primeLogSum n - Real.log n) := by
    nlinarith
  have hU' : primeLogSum n - Real.log n ≤ 1 + Real.log 4 := le_of_mul_le_mul_left hupper ha
  have hL' : -3 ≤ primeLogSum n - Real.log n := le_of_mul_le_mul_left hlower ha
  -- passage from x to n = ⌊x⌋₊
  have hlog1 : Real.log n ≤ Real.log x := Real.log_le_log ha hnx
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  rw [abs_le]
  constructor <;> linarith

end MertensV3
