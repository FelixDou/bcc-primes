import MsPlan

namespace MellinWork721
open Finset Complex

theorem norm_mobius_twist_le_one (q k : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    simp
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hpow : ‖(k : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hkpos ((t : ℂ) * I)
    simpa using h
  rcases ArithmeticFunction.moebius_eq_or k with h | h | h
  · simp [h]
  · simpa only [h, Int.cast_one, one_mul, norm_mul, hpow, mul_one] using χ.norm_le_one k
  · simpa only [h, Int.cast_neg, Int.cast_one, neg_one_mul, norm_mul, norm_neg, hpow,
      mul_one] using χ.norm_le_one k

theorem norm_outer_twist_le_one (q u : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hu : 0 < u) : ‖χ u * (u : ℂ) ^ ((t : ℂ) * I)‖ ≤ 1 := by
  have hpow : ‖(u : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hu) ((t : ℂ) * I)
  simpa only [norm_mul, hpow, mul_one] using χ.norm_le_one u

theorem trivial_inner (D a b : ℝ) (hD : 0 < D) (ha : 0 < a) (hb : b ≤ 2 * D)
    (u q : ℕ) (hu : 0 < u) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
        ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ ≤
      2 * D / (u : ℝ) := by
  have huR : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hsub : Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊ ⊆ Icc 1 ⌊2 * D / (u : ℝ)⌋₊ := by
    intro k hk
    apply mem_Icc.mpr
    constructor
    · exact (Nat.ceil_pos.mpr (div_pos ha huR)).trans_le (mem_Icc.mp hk).1
    · exact (mem_Icc.mp hk).2.trans
        (Nat.floor_mono (div_le_div_of_nonneg_right hb huR.le))
  calc
    _ ≤ ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
        ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊, (1 : ℝ) :=
      sum_le_sum (fun k _ => norm_mobius_twist_le_one q k χ t)
    _ = ((Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊).card : ℝ) := by simp
    _ ≤ ((Icc 1 ⌊2 * D / (u : ℝ)⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (⌊2 * D / (u : ℝ)⌋₊ : ℝ) := by simp
    _ ≤ 2 * D / (u : ℝ) := Nat.floor_le (by positivity)

end MellinWork721
