import BoxB3

namespace BoxB3

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  simpa only [e, Complex.ofReal_intCast, mul_comm] using Complex.exp_int_mul_two_pi_mul_I n

lemma e_sub_int (x : ℝ) (n : ℤ) : e (x - n) = e x := by
  have hh := e_add (x - n) n
  rw [sub_add_cancel, e_int, mul_one] at hh
  exact hh.symm

lemma e_conj (x : ℝ) : star (e x) = e (-x) := by
  simp only [e, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, map_ofNat]
  congr 1
  ring

lemma e_mul_conj (x y : ℝ) : e x * star (e y) = e (x - y) := by
  rw [e_conj, ← e_add, sub_eq_add_neg]

lemma mem_symBox (A : ℝ) (h : ℤ) : h ∈ symBox A ↔ |(h : ℝ)| ≤ A := by
  simp only [symBox, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have hh2 : (h : ℝ) ≤ A := (Int.le_floor.mp h2)
    have hh1 : (-(h : ℝ)) ≤ A := by
      exact_mod_cast (Int.le_floor.mp (by omega : -h ≤ ⌊A⌋))
    exact ⟨by linarith, hh2⟩
  · rintro ⟨h1, h2⟩
    have hh1 : -h ≤ ⌊A⌋ := Int.le_floor.mpr (by simpa using (show -(h : ℝ) ≤ A by linarith))
    exact ⟨by omega, Int.le_floor.mpr h2⟩

lemma card_symBox_le (B : ℝ) (hB : 0 ≤ B) : ((symBox B).card : ℝ) ≤ 2 * B + 1 := by
  have hf : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hn : 0 ≤ ⌊B⌋ + 1 - -⌊B⌋ := by omega
  have he : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = (⌊B⌋ : ℝ) + 1 - -(⌊B⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [symBox, Int.card_Icc, he]
  have hh := Int.floor_le B
  linarith

lemma mterm_nonneg (B x : ℝ) (hB : 0 ≤ B) : 0 ≤ mterm B x := by
  unfold mterm dZ
  split_ifs
  · exact hB
  · exact le_min hB (inv_nonneg.mpr (abs_nonneg _))

lemma e_denom_lower (x : ℝ) : 4 * dZ x ≤ ‖e x - 1‖ := by
  let t := x - (round x : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hp : 0 < Real.pi := Real.pi_pos
  have hj := Real.mul_le_sin (x := Real.pi * |t|)
    (mul_nonneg hp.le (abs_nonneg t)) (by nlinarith)
  have hcalc : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  rw [hcalc] at hj
  have hs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
    by_cases h : 0 ≤ t
    · have hh : 0 ≤ Real.sin (Real.pi * t) := by
        simpa only [abs_of_nonneg h] using (le_trans (by positivity : 0 ≤ 2 * |t|) hj)
      simp only [abs_of_nonneg h, abs_of_nonneg hh]
    · have hh : Real.sin (Real.pi * t) ≤ 0 := by
        simp only [abs_of_nonpos (le_of_not_ge h), mul_neg, Real.sin_neg] at hj
        nlinarith [abs_nonneg t]
      rw [abs_of_nonpos (le_of_not_ge h), mul_neg, Real.sin_neg, abs_of_nonpos hh]
  rw [hs] at hj
  have he : e x = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    rw [← e_sub_int x (round x)]
    dsimp [e, t]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * t / 2 = Real.pi * t := by ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change 4 * |t| ≤ 2 * |Real.sin (Real.pi * t)|
  linarith

lemma geom_identity (B x : ℝ) (hB : 0 ≤ B) :
    (∑ k ∈ symBox B, e ((k : ℝ) * x)) * (1 - e x) =
      e ((-⌊B⌋ : ℤ) * x) - e (((⌊B⌋ + 1 : ℤ) : ℝ) * x) := by
  have hf : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have he : (⌊B⌋.toNat : ℤ) = ⌊B⌋ := Int.toNat_of_nonneg hf
  have tel := Finset.sum_Ico_int_sub ⌊B⌋.toNat (fun k : ℤ => e ((k : ℝ) * x))
  rw [he] at tel
  calc
    _ = ∑ k ∈ symBox B, (e ((k : ℝ) * x) - e (((k + 1 : ℤ) : ℝ) * x)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, e_add]
      ring
    _ = _ := by
      rw [symBox, Finset.sum_Icc_eq_sum_Ico_add _ (by omega), tel]
      ring

lemma geom_trivial (B x : ℝ) (hB : 0 ≤ B) :
    ‖∑ k ∈ symBox B, e ((k : ℝ) * x)‖ ≤ 2 * B + 1 := by
  calc
    _ ≤ ∑ k ∈ symBox B, ‖e ((k : ℝ) * x)‖ := norm_sum_le _ _
    _ = ((symBox B).card : ℝ) := by simp only [e_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := card_symBox_le B hB

lemma geom_recip (B x : ℝ) (hB : 0 ≤ B) (hx : dZ x ≠ 0) :
    ‖∑ k ∈ symBox B, e ((k : ℝ) * x)‖ ≤ (dZ x)⁻¹ := by
  have hd : 0 < dZ x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
  have hh := congrArg norm (geom_identity B x hB)
  rw [norm_mul, norm_sub_rev (1 : ℂ) (e x)] at hh
  have hnum : ‖e ((-⌊B⌋ : ℤ) * x) - e (((⌊B⌋ + 1 : ℤ) : ℝ) * x)‖ ≤ 2 := by
    calc
      _ ≤ ‖e ((-⌊B⌋ : ℤ) * x)‖ + ‖e (((⌊B⌋ + 1 : ℤ) : ℝ) * x)‖ := norm_sub_le _ _
      _ = 2 := by rw [e_norm, e_norm]; norm_num
  have hlow := e_denom_lower x
  have hprod : ‖∑ k ∈ symBox B, e ((k : ℝ) * x)‖ * dZ x ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hlow (norm_nonneg (∑ k ∈ symBox B, e ((k : ℝ) * x)))
    nlinarith
  rw [← one_div]
  exact (le_div_iff₀ hd).2 hprod

lemma geom_mterm (B x : ℝ) (hB : 0 ≤ B) :
    ‖∑ k ∈ symBox B, e ((k : ℝ) * x)‖ ≤ 2 * mterm B x + 1 := by
  by_cases hx : dZ x = 0
  · simpa only [mterm, ite_eq_left hx] using geom_trivial B x hB
  · rw [mterm, ite_eq_right hx]
    by_cases hb : B ≤ (dZ x)⁻¹
    · rw [min_eq_left hb]
      exact geom_trivial B x hB
    · rw [min_eq_right (le_of_not_ge hb)]
      have hh := geom_recip B x hB hx
      have hn : 0 ≤ (dZ x)⁻¹ := inv_nonneg.mpr (abs_nonneg _)
      linarith

end BoxB3
