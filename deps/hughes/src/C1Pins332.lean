import CleanC1

/-!
# C1 proof: the pin conjunct of `CleanC1.C1`

`C1_of_main` reduces `CleanC1.C1` to its main implication by proving all 15 pins. The pin proofs
follow the verification of the C1 parameter pins, rebuilt here.
-/

namespace C1P332

open CleanC1

theorem dZ_half_sub (h : ℤ) : BoxB3.dZ (1 / 2 - (h : ℝ)) = 1 / 2 := by
  unfold BoxB3.dZ
  have hr : round ((1 : ℝ) / 2 - h) = 1 - h := by
    rw [round_eq, show (1 : ℝ) / 2 - h + 1 / 2 = ((1 - h : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
  rw [hr]
  push_cast
  rw [show (1 : ℝ) / 2 - h - (1 - h) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]

theorem C1_of_main
    (hmain : BoxB3.NormBound →
      ∀ (Cb G0 G1 : ℝ) (Y L A0 A1 A2 theta : ℝ) (psi : ℝ → ℝ) (g : ℝ → ℂ),
        Hyp Cb G0 G1 Y L A0 A1 A2 theta psi g →
        Reg.IsBound (W Y theta A1 A2 psi) (C1const Cb G0 G1 * Y * decay Y L A0)) : C1 := by
  have r1 : Real.rpow 1 1 = 1 := by simp [Real.rpow_eq_pow]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmain⟩
  · norm_num [C1const]
  · norm_num [C1const]
  · norm_num [C1const]
  · decide
  · decide
  · decide
  · rw [Fintype.card_prod, Fintype.card_coe]
    simp [BoxB3.symBox]
  · rw [Fintype.card_prod, Fintype.card_coe]
    simp [BoxB3.symBox]
  · intro x
    simp
  · intro theta psi k l
    simp [kernel]
  · intro L A0
    simp [decay]
  · simp [decay]
    ring
  · intro k hk1 hk h _
    rw [r1] at hk ⊢
    have hk' : k = 1 := le_antisymm (by exact_mod_cast hk) hk1
    subst hk'
    simp only [Nat.cast_one, div_one]
    rw [dZ_half_sub]
    norm_num
  · intro H
    have := H 1 le_rfl (by rw [r1]; simp) 0 (by simp)
    rw [r1] at this
    simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero] at this
    have h2 := dZ_half_sub 0
    simp only [Int.cast_zero, sub_zero] at h2
    rw [h2] at this
    norm_num at this
  · intro xi A1 A2 k l
    simp only [BoxB3.Vmat, BoxB3.e, det]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring

end C1P332
