import Cof2T3

/-! Proof of the frozen n109 statement. No imports of other workers' proofs. -/
namespace AstraGridPins1094

open Cof2T3

theorem ratio_at_one : rho 1 = 2 := by
  norm_num [rho]

/-- The entire natural interval 5..8 lies in the third cell. The upper endpoint
is included, while 4 is excluded. This proves both requested index values. -/
theorem index_three (d : ℕ) (hlo : 4 < d) (hhi : d ≤ 8) : cellIdx 1 d = 3 := by
  have log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log_four : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have log_eight : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have dlow : (4 : ℝ) < (d : ℝ) := by exact_mod_cast hlo
  have dhigh : (d : ℝ) ≤ 8 := by exact_mod_cast hhi
  have dpos : (0 : ℝ) < (d : ℝ) := by linarith
  have lower := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) dlow
  have upper := Real.log_le_log dpos dhigh
  rw [log_four] at lower
  rw [log_eight] at upper
  unfold cellIdx
  rw [ratio_at_one, Nat.ceil_eq_iff (by norm_num : (3 : ℕ) ≠ 0)]
  constructor
  · rw [lt_div_iff₀ log_two_pos]
    push_cast
    linarith
  · rw [div_le_iff₀ log_two_pos]
    push_cast
    linarith

theorem index_at_one : cellIdx 1 1 = 0 := by
  simp [cellIdx]

theorem lower_at_five : cLo 1 5 = 4 := by
  unfold cLo
  rw [index_three 5 (by norm_num) (by norm_num), ratio_at_one]
  rw [show ((3 : ℕ) : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

theorem upper_at_five : cHi 1 5 = 8 := by
  unfold cHi
  rw [index_three 5 (by norm_num) (by norm_num), ratio_at_one, Real.rpow_natCast]
  norm_num

theorem fifth_root : ((32 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 32 := by
  rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem rejected_rectangle : ¬ RectOK ((32 : ℝ) ^ (5 : ℕ)) 1 2 := by
  intro h
  have hfirst := h.1
  rw [fifth_root] at hfirst
  norm_num at hfirst

theorem accepted_rectangle : RectOK ((32 : ℝ) ^ (5 : ℕ)) 16 32 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · rw [fifth_root]
    norm_num
  · have base : (1 : ℝ) ≤ (32 : ℝ) ^ (5 : ℕ) := by norm_num
    have powers := Real.rpow_le_rpow_of_exponent_le base
      (by norm_num : (1 / 5 : ℝ) ≤ (4 / 5 : ℝ))
    rw [fifth_root] at powers
    linarith

theorem gridPins : Cof2T3.GridPins := by
  exact ⟨ratio_at_one, index_three 8 (by norm_num) (by norm_num),
    index_three 5 (by norm_num) (by norm_num), index_at_one,
    lower_at_five, upper_at_five, rejected_rectangle, accepted_rectangle⟩

/-- Reject the floor-for-ceiling mutation and the incorrect lower boundary 15. -/
theorem controls : cellIdx 1 5 ≠ 2 ∧ ¬ RectOK ((32 : ℝ) ^ (5 : ℕ)) 15 30 := by
  constructor
  · rw [index_three 5 (by norm_num) (by norm_num)]
    norm_num
  · intro h
    have hfirst := h.1
    rw [fifth_root] at hfirst
    norm_num at hfirst


end AstraGridPins1094
