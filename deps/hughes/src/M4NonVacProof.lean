import MainM4

/-!
Proof of `MainM4.M4NonVac` (node n12 of Main).

Witness: the frozen bump `MainM4.bump s = expNegInvGlue (1 - s ^ 2)`.
It is smooth (composition of `expNegInvGlue` with a polynomial), vanishes for `1 ≤ |s|`
(so its support lies in `[-1, 1]`), and `MainM4.bump 0 = exp (-1) ≠ 0`.
The frozen file is imported unchanged; nothing in it is restated.
-/

open Set
open scoped ContDiff

namespace M4NonVacProof

lemma bump_eq_zero (s : ℝ) (hs : 1 ≤ |s|) : MainM4.bump s = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have h := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg s) |>.2 hs
  nlinarith [sq_abs s]

lemma bump_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) MainM4.bump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma bump_compact : HasCompactSupport MainM4.bump := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro s hs
  apply bump_eq_zero
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · exact (by linarith : 1 ≤ -s).trans (neg_le_abs s)
  · exact hs.le.trans (le_abs_self s)

lemma bump_at_zero : MainM4.bump 0 = Real.exp (-1) := by
  norm_num [MainM4.bump, expNegInvGlue]

theorem main : MainM4.M4NonVac := by
  refine ⟨MainM4.bump, bump_smooth, bump_compact, ?_⟩
  intro h
  have h0 := congrFun h 0
  rw [bump_at_zero] at h0
  exact (Real.exp_pos (-1)).ne' h0

end M4NonVacProof
