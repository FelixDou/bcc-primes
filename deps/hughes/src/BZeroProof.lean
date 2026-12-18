import EngineB
/-! Zero pins and control, adapted from the graph-recorded audit proof. -/
open Engine Dirty Reg Count

namespace BZeroProof

/-- (a) Every pin of BZeroPins is true, so the conjunct of `B` is not a hidden falsity. -/
theorem pins : Engine.BZeroPins := by
  refine ⟨inv_zero, Real.zero_rpow (by norm_num), ?_, Real.rpow_one 0, ?_, ?_,
    ENNReal.ofReal_eq_zero.2 (by norm_num), ?_, ?_⟩
  · rw [Real.exp_zero, Real.one_rpow]
  · rw [Real.exp_zero]; simp
  · rw [Real.rpow_one]; simp
  · intro C; rw [Real.zero_rpow (by norm_num), mul_zero, ENNReal.ofReal_zero]
  · intro K0 hK0 X hX
    refine ⟨Real.exp_pos _, fun h => ?_⟩
    simp only [Engine.BFirst, h, Real.exp_zero, Real.one_rpow]

/-- (b) The zero control BZeroControl is true as stated. -/
theorem control : Engine.BZeroControl := by
  rintro X k G hY ⟨Dd, hom, h1, h2⟩ hT
  have hY02 : (1 : ℝ) ≤ k.Y ^ (0.2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have h := hT Dd hom h1 h2 1 le_rfl (by exact_mod_cast hY02)
  have hpos : 0 < k.Y ^ (-0.7 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h0 : Dirty.dZ (((1 : ℕ) : ℝ) * (Dd : ℝ) * 0) = 0 := by simp [Dirty.dZ]
  rw [h0] at h
  linarith

end BZeroProof
