import BoxB3

/-! Proofs of `BoxB3.DefsPins` and `BoxB3.NonVac` against the frozen BoxB3.lean. -/

namespace BoxB3

open Matrix

lemma round_val (x : ℝ) (n : ℤ) (h1 : (n : ℝ) - 1 / 2 ≤ x) (h2 : x < n + 1 / 2) :
    round x = n := by
  rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith

lemma dZ_val (x : ℝ) (n : ℤ) (h1 : (n : ℝ) - 1 / 2 ≤ x) (h2 : x < n + 1 / 2) :
    dZ x = |x - n| := by
  unfold dZ; rw [round_val x n h1 h2]

lemma mem_symBox (A : ℝ) (h : ℤ) : h ∈ symBox A ↔ |(h : ℝ)| ≤ A := by
  unfold symBox
  rw [Finset.mem_Icc, ← abs_le, ← Int.cast_abs, ← Int.le_floor]

lemma card_symBox_nat (n : ℕ) : (symBox (n : ℝ)).card = 2 * n + 1 := by
  unfold symBox
  rw [Int.floor_natCast, Int.card_Icc]
  omega

lemma mterm_nonneg (B x : ℝ) (hB : 0 ≤ B) : 0 ≤ mterm B x := by
  unfold mterm
  split_ifs with h
  · exact hB
  · exact le_min hB (inv_nonneg.mpr (abs_nonneg _))

lemma dZ_zero : dZ 0 = 0 := by
  unfold dZ; simp

lemma e_eq (x : ℝ) : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  unfold e; congr 1; push_cast; ring

theorem defsPins : DefsPins := by
  refine ⟨?_, ?_, ?_, ?_, mem_symBox, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dZ_val _ 0 (by norm_num) (by norm_num)]; norm_num [abs_of_pos]
  · rw [dZ_val _ 1 (by norm_num) (by norm_num)]; norm_num [abs_of_neg]
  · rw [dZ_val _ (-1) (by norm_num) (by norm_num)]; norm_num [abs_of_neg]
  · rw [dZ_val _ 2 (by norm_num) (by norm_num)]; norm_num
  · have : (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 := by norm_num
    unfold symBox
    rw [show ⌊(5 / 2 : ℝ)⌋ = 2 by rw [Int.floor_eq_iff]; norm_num, Int.card_Icc]; rfl
  · have := card_symBox_nat 0; simpa using this
  · unfold symBox
    rw [show ⌊(-1 / 2 : ℝ)⌋ = -1 by rw [Int.floor_eq_iff]; norm_num, Int.card_Icc]; rfl
  · intro B ξ; unfold mterm; simp [dZ_zero]
  · intro B ξ h hz; unfold mterm; rw [ite_eq_left_iff]; intro hn; exact absurd hz hn
  · have hd : dZ (1 / 4) = 1 / 4 := by
      rw [dZ_val _ 0 (by norm_num) (by norm_num)]; norm_num [abs_of_pos]
    unfold mterm; rw [hd]; norm_num
  · have hd : dZ (1 / 4) = 1 / 4 := by
      rw [dZ_val _ 0 (by norm_num) (by norm_num)]; norm_num [abs_of_pos]
    unfold mterm; rw [hd]; norm_num
  · have hd : dZ (7 / 2) = 1 / 2 := by
      rw [dZ_val _ 4 (by norm_num) (by norm_num)]; norm_num [abs_of_neg]
    unfold mterm; rw [hd]; norm_num
  · rw [e_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [e_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [this, Real.cos_pi, Real.sin_pi]; simp
  · unfold e
    have : 2 * Real.pi * Complex.I * ((3 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  · intro h k hh hk
    unfold Vmat
    rw [hh, hk, e_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : 2 * Real.pi * ((1 / 4 : ℝ) * ((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ)) = -(Real.pi / 2) := by
      push_cast; ring
    rw [this, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [Fintype.card_coe]
    have := card_symBox_nat 2; simpa using this
  · refine ⟨zero_le_one, fun x => ?_⟩
    rw [Matrix.one_mulVec]; simp
  · rintro ⟨-, hb⟩
    have := hb (fun _ => 1)
    simp [Reg.normSq, Matrix.one_mulVec] at this
    norm_num at this

lemma num1 (L : ℝ) (hL : L ≤ 199) :
    16 * ((10000 / 100 + 1) * (1000000 + 100 * L)) < 40001 * 1000000 := by
  nlinarith

lemma num2 (L : ℝ) (hL : L ≤ 199) :
    40 * ((10000 / 100 + 1) * (1000000 + 100 * L)) < 20001 * 2000001 := by
  nlinarith

theorem nonVac : NonVac := by
  unfold NonVac NonVacAt
  have hlog : Real.log (2 * ((100 : ℕ) : ℝ)) ≤ 199 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((100 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have hlog0 : 0 ≤ Real.log (2 * ((100 : ℕ) : ℝ)) :=
    Real.log_nonneg (by norm_num)
  have c2A : (symBox (2 * 10000)).card = 40001 := by
    have := card_symBox_nat 20000
    rw [show (2 * 10000 : ℝ) = ((20000 : ℕ) : ℝ) by norm_num, this]
  have cA : (symBox 10000).card = 20001 := by
    have := card_symBox_nat 10000
    rw [show (10000 : ℝ) = ((10000 : ℕ) : ℝ) by norm_num, this]
  have cB : (symBox 1000000).card = 2000001 := by
    have := card_symBox_nat 1000000
    rw [show (1000000 : ℝ) = ((1000000 : ℕ) : ℝ) by norm_num, this]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · norm_num
  · apply Finset.sum_pos'
    · intro i _; exact mterm_nonneg _ _ (by norm_num)
    · refine ⟨0, ?_, ?_⟩
      · rw [mem_symBox]; norm_num
      · unfold mterm; simp [dZ_zero]
  · rw [c2A]
    have := num1 _ hlog
    push_cast at this ⊢
    exact this
  · rw [cA, cB]
    have := num2 _ hlog
    push_cast at this ⊢
    exact this

end BoxB3
