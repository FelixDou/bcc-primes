import PinsB3

/-! The B3 root `BoxB3.Main` from the pieces `SumBound` (n13) and `GramBound` (n14).
`DefsPins` is `BoxB3.defsPins` of PinsB3.lean; `NormBound` is derived here from the two pieces:
the Gram sum is `2 * S + #symBox (2A) ≤ 32 F + 4A + 1 ≤ 40 F`, where
`F = (A/d + 1)(B + d log 2d) ≥ (A + d) log 2d ≥ (A + 1)/2`. -/

namespace BoxB3

open Matrix

lemma isBound_mono {m k : Type} [Fintype m] [Fintype k] (M : Matrix m k ℂ) {c c' : ℝ}
    (h : Reg.IsBound M c) (hcc : c ≤ c') : Reg.IsBound M c' := by
  obtain ⟨hc, hb⟩ := h
  refine ⟨le_trans hc hcc, fun x => ?_⟩
  have hx : 0 ≤ Reg.normSq x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc Reg.normSq (M *ᵥ x) ≤ c ^ 2 * Reg.normSq x := hb x
    _ ≤ c' ^ 2 * Reg.normSq x := by
      apply mul_le_mul_of_nonneg_right _ hx
      exact pow_le_pow_left₀ hc hcc 2

lemma card_symBox_two_le (A : ℝ) (hA : 0 ≤ A) : ((symBox (2 * A)).card : ℝ) ≤ 4 * A + 1 := by
  unfold symBox
  rw [Int.card_Icc]
  have h0 : 0 ≤ ⌊2 * A⌋ := Int.floor_nonneg.mpr (by linarith)
  have h1 : ((⌊2 * A⌋ : ℤ) : ℝ) ≤ 2 * A := Int.floor_le _
  have e : ⌊2 * A⌋ + 1 - -⌊2 * A⌋ = 2 * ⌊2 * A⌋ + 1 := by ring
  have hnn : (0 : ℤ) ≤ 2 * ⌊2 * A⌋ + 1 := by omega
  have e2 : (((2 * ⌊2 * A⌋ + 1).toNat : ℕ) : ℝ) = 2 * ((⌊2 * A⌋ : ℤ) : ℝ) + 1 := by
    have : (((2 * ⌊2 * A⌋ + 1).toNat : ℕ) : ℤ) = 2 * ⌊2 * A⌋ + 1 := Int.toNat_of_nonneg hnn
    have h3 : ((((2 * ⌊2 * A⌋ + 1).toNat : ℕ) : ℤ) : ℝ) = (((2 * ⌊2 * A⌋ + 1 : ℤ)) : ℝ) := by
      rw [this]
    push_cast at h3
    exact h3
  rw [e, e2]
  linarith

theorem normBound_of (h1 : SumBound) (h2 : GramBound) : NormBound := by
  intro c d q ξ A B hd hcop hdq hξ hA hB
  have hG := h2 ξ A B hA hB
  apply isBound_mono _ hG
  apply Real.sqrt_le_sqrt
  have hS := h1 c d q ξ A B hd hcop hdq hξ hA hB
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc := card_symBox_two_le A hA
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hlog : Real.log 2 ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hAd : 0 ≤ A / (d : ℝ) + 1 := by positivity
  have e1 : (A / (d : ℝ) + 1) * ((d : ℝ) * Real.log (2 * (d : ℝ))) =
      (A + (d : ℝ)) * Real.log (2 * (d : ℝ)) := by
    field_simp
  have e2 : (A / (d : ℝ) + 1) * ((d : ℝ) * Real.log (2 * (d : ℝ))) ≤
      (A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ hAd
    linarith
  have e3 : (A + 1) * (1 / 2) ≤ (A + (d : ℝ)) * Real.log (2 * (d : ℝ)) := by
    apply mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

/-- The B3 root from its two analytic pieces. -/
theorem main_of (h1 : SumBound) (h2 : GramBound) : Main :=
  ⟨defsPins, h1, h2, normBound_of h1 h2⟩

end BoxB3
