import V560Pieces

/-!
# Proof of the piece `V560.Bump` (seat unit): the two cutoffs as `ContDiffBump`s.
-/

namespace V560B

open Reg Count Dirty Engine EngineRoot EnginePair

/-- `ψ`: the bump at `0` with `rIn = 4`, `rOut = 5`. -/
noncomputable def bψ : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩

/-- `η`: the bump at `5/2` with `rIn = 1/2`, `rOut = 3/2`. -/
noncomputable def bη : ContDiffBump (5 / 2 : ℝ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩

theorem bump : V560.Bump := by
  refine ⟨bψ, bη, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bψ.contDiff
  · exact bψ.hasCompactSupport
  · intro u
    rw [abs_le]
    exact ⟨by linarith [bψ.nonneg (x := u)], bψ.le_one⟩
  · intro u hu
    have : u ∉ Function.support (bψ : ℝ → ℝ) := by
      rw [bψ.support_eq]
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
      show 5 ≤ |u|
      linarith
    simpa [Function.mem_support] using this
  · intro u hu
    apply bψ.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hu
  · exact bη.contDiff
  · intro u
    rw [abs_le]
    exact ⟨by linarith [bη.nonneg (x := u)], bη.le_one⟩
  · intro u hu
    have : u ∉ Function.support (bη : ℝ → ℝ) := by
      rw [bη.support_eq]
      simp only [Metric.mem_ball, Real.dist_eq, not_lt]
      show 3 / 2 ≤ |u - 5 / 2|
      rcases hu with hu | hu
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simpa [Function.mem_support] using this
  · intro u h1 h4
    apply ne_of_gt
    apply bη.pos_of_mem_ball
    simp only [Metric.mem_ball, Real.dist_eq]
    show |u - 5 / 2| < 3 / 2
    rw [abs_lt]
    constructor <;> linarith

end V560B
