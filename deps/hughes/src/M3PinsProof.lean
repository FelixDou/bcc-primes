import MainM3
set_option pp.numericTypes true
namespace M3IndependentAudit

private theorem root_pow (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (hn : n ≠ 0) :
    (b ^ n) ^ (1 / (n : ℝ)) = b := by
  simpa only [one_div] using Real.pow_rpow_inv_natCast hb hn

private theorem negative_half (b : ℝ) (hb : b < 0) : b ^ (1 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hb]
  rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]

theorem checked_pins : MainM3.M3Pins := by
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    convert root_pow 2 (by norm_num) 2 (by norm_num) using 1 <;> norm_num
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    convert root_pow 3 (by norm_num) 2 (by norm_num) using 1 <;> norm_num
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    convert root_pow 4 (by norm_num) 2 (by norm_num) using 1 <;> norm_num
  have h100 : ((2 : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ) = 2 := by
    convert root_pow 2 (by norm_num) 100 (by norm_num) using 1 <;> norm_num
  have h1024 : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
    convert root_pow 2 (by norm_num) 10 (by norm_num) using 1 <;> norm_num
  have h20 : (((20 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ)) = 20 := by
    exact root_pow 20 (by norm_num) 10 (by norm_num)
  have hsmall : ⌊(1 / 2 : ℝ) ^ (0.01 : ℝ)⌋₊ = 0 := by
    apply Nat.floor_eq_zero.mpr
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hboundary : ⌊((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ)⌋₊ = 1 := by
    have lower : (1 : ℝ) ≤ ((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have upper0 : ((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ) <
        ((2 : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
    have upper : ((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ) < 2 := by
      rwa [h100] at upper0
    apply (Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) (0.01 : ℝ))).mpr
    exact ⟨by simpa only [Nat.cast_one] using lower,
      by simpa only [Nat.cast_one, one_add_one_eq_two] using upper⟩
  unfold MainM3.M3Pins
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [negative_half (-4) (by norm_num)]; norm_num
  · norm_num
  · rw [h4]; norm_num
  · rw [h9]; norm_num
  · rw [h16]; norm_num
  · norm_num
  · exact hsmall
  · norm_num
  · exact hboundary
  · rw [h100]; norm_num
  · norm_num
  · rw [h1024]
  · rw [h20, ← Real.exp_mul]; congr 1; norm_num
  · norm_num
  · intro M; norm_num
  · norm_num
  · intro A0 hA0; apply Real.zero_rpow; linarith
  · intro G; norm_num
  · intro K; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

-- Excluded edge: R=0 is equivalent to L<=0 for this exact real-rpow convention.
theorem ceil_half_zero (L : ℝ) : ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ = 0 ↔ L ≤ 0 := by
  rw [Nat.ceil_eq_zero]
  constructor
  · intro h
    by_contra hL
    have hLp : 0 < L := lt_of_not_ge hL
    have : 0 < L ^ (1 / 2 : ℝ) / 2 := div_pos (Real.rpow_pos_of_pos hLp _) (by norm_num)
    linarith
  · intro hL
    rcases eq_or_lt_of_le hL with hL | hL
    · subst L; norm_num
    · rw [negative_half L hL]; norm_num

-- A control rejecting the erroneous zero-root convention.
example : ¬ (∀ M : ℂ, ‖M‖ ^ ((1 : ℝ) / (2 * ((0 : ℕ) : ℝ))) = 0) := by
  intro h
  have := h 0
  norm_num at this

end M3IndependentAudit
