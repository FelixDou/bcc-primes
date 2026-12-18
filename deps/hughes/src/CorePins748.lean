import MsCore

/-!
# unit: CorePins (n51) through the gate

The pins of the shared definitions of `MsCore` (the analytic-core chain, the paper lines 857-867):
values of `wt` on each piece, `ker 1 1 = 3/2`, `Tp` and `hp` at `X = e`, `invZ 1 = 0`, the empty and the
one-term `pre`, and `Hq 1 1 = 2 log 3`. Each is a direct evaluation; no input.
-/

namespace CorePins748

open ArcsMS ArcsMSCore Complex Finset

lemma wt_half : wt 1 (1 / 2) = 1 := by
  rw [wt, if_pos (by norm_num : (0 : ℝ) < 1 / 2),
    max_eq_left (by norm_num : (0 : ℝ) ≤ 1 + 1 - 1 / 2),
    max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
  norm_num

lemma wt_three_halves : wt 1 (3 / 2) = 1 / 2 := by
  rw [wt, if_pos (by norm_num : (0 : ℝ) < 3 / 2),
    max_eq_left (by norm_num : (0 : ℝ) ≤ 1 + 1 - 3 / 2),
    max_eq_right (by norm_num : (1 : ℝ) - 3 / 2 ≤ 0)]
  norm_num

lemma wt_three : wt 1 3 = 0 := by
  rw [wt, if_pos (by norm_num : (0 : ℝ) < 3),
    max_eq_right (by norm_num : (1 : ℝ) + 1 - 3 ≤ 0),
    max_eq_right (by norm_num : (1 : ℝ) - 3 ≤ 0)]
  norm_num

lemma wt_zero : wt 1 0 = 0 := by
  rw [wt, if_neg (lt_irrefl (0 : ℝ))]

lemma wt_neg : wt 2 (-1) = 0 := by
  rw [wt, if_neg (by norm_num : ¬ (0 : ℝ) < -1)]

lemma ker_one : ker 1 1 = 3 / 2 := by
  have h2 : (((1 + 1 : ℝ) : ℂ)) ^ ((1 : ℂ) + 1) = 4 := by
    have e1 : ((1 : ℂ) + 1) = ((2 : ℕ) : ℂ) := by norm_num
    rw [e1, Complex.cpow_natCast]
    norm_num
  rw [ker, h2]
  norm_num

lemma Tp_e : Tp 1 0 (Real.exp 1) = 1 := by
  rw [Tp, Real.log_exp, Real.one_rpow]

lemma hp_e : hp 2 (Real.exp 1) = 1 := by
  rw [hp, Real.log_exp, Real.one_rpow]

lemma invZ_one : invZ 1 = 0 := by
  rw [invZ, Function.update_self]

lemma pre_half {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : pre χ t (1 / 2) = 0 := by
  have hf : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  rw [pre, hf, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]

lemma pre_one (χ : DirichletCharacter ℂ 1) (t : ℝ) : pre χ t 1 = 1 := by
  rw [pre, Nat.floor_one, Finset.Icc_self, Finset.sum_singleton, mc]
  have h1 : χ ((1 : ℕ) : ZMod 1) = 1 := by rw [Nat.cast_one, map_one]
  rw [h1]
  simp

lemma Hq_one : Hq 1 1 = 2 * Real.log 3 := by
  have h3 : ((1 : ℕ) : ℝ) + 2 = 3 := by norm_num
  rw [Hq, h3, mul_one]
  ring

/-- **CorePins** (n51). -/
theorem main : CorePins :=
  ⟨wt_half, wt_three_halves, wt_three, wt_zero, wt_neg, ker_one, Tp_e, hp_e, invZ_one,
    fun _ χ t => pre_half χ t, fun χ t => pre_one χ t, Hq_one⟩

end CorePins748
