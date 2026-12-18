import ConductorCount907

namespace Conductor907
open Classical Finset TypeI TypeIPlan
noncomputable section

def piece (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (A : Finset (DirichletCharacter ℂ y)) : ℂ :=
  (1 / (((y.totient : ℝ) : ℂ))) *
    ∑ χ ∈ A, (starRingEnd ℂ) (χ (ν : ZMod y)) *
      ∑ N ∈ s, F N * χ (N : ZMod y)

theorem char_sum_norm (y : ℕ) [NeZero y] (χ : DirichletCharacter ℂ y)
    (F : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ N ∈ s, F N * χ (N : ZMod y)‖ ≤ ∑ N ∈ s, ‖F N‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun N _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

theorem piece_norm (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (A : Finset (DirichletCharacter ℂ y)) (M : ℝ)
    (hM : ∑ N ∈ s, ‖F N‖ ≤ M) :
    ‖piece y ν F s A‖ ≤ M * A.card / y.totient := by
  have hp : 0 ≤ (y.totient : ℝ) := Nat.cast_nonneg _
  have hterm (χ : DirichletCharacter ℂ y) :
      ‖(starRingEnd ℂ) (χ (ν : ZMod y)) * ∑ N ∈ s, F N * χ (N : ZMod y)‖ ≤ M := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      ((char_sum_norm y χ F s).trans hM)
  unfold piece
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    _ ≤ (1 / (y.totient : ℝ)) * ∑ χ ∈ A, M :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun χ _ => hterm χ))
        (by positivity)
    _ = M * A.card / y.totient := by simp [div_eq_mul_inv]; ring

theorem unit_iff (y : ℕ) (ν : ℤ) :
    IsUnit (ν : ZMod y) ↔ Nat.Coprime y ν.natAbs := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime]
  simp

theorem conj_char_unit (y : ℕ) [NeZero y] (χ : DirichletCharacter ℂ y)
    (a : ZMod y) (ha : IsUnit a) :
    (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
  rcases ha with ⟨u, rfl⟩
  change star (χ (u : ZMod y)) = _
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

theorem full_piece (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (hν : Nat.Coprime y ν.natAbs) :
    piece y ν F s univ =
      ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), F N := by
  have hp : (y.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.ne_zero_of_lt (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne y))))
  have hunit := (unit_iff y ν).mpr hν
  have hkernel (N : ℕ) :
      ∑ χ : DirichletCharacter ℂ y,
          (starRingEnd ℂ) (χ (ν : ZMod y)) * χ (N : ZMod y) =
        if (N : ℤ) ≡ ν [ZMOD (y : ℤ)] then (y.totient : ℂ) else 0 := by
    simp_rw [conj_char_unit y _ _ hunit]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit]
    have he : (ν : ZMod y) = (N : ZMod y) ↔ (N : ℤ) ≡ ν [ZMOD (y : ℤ)] := by
      rw [eq_comm]
      simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff (N : ℤ) ν y)
    simp only [he]
  unfold piece
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [sum_filter]
  apply sum_congr rfl
  intro N _
  have hr : (∑ χ : DirichletCharacter ℂ y,
      (starRingEnd ℂ) (χ (ν : ZMod y)) * (F N * χ (N : ZMod y))) =
      F N * (∑ χ : DirichletCharacter ℂ y,
        (starRingEnd ℂ) (χ (ν : ZMod y)) * χ (N : ZMod y)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro χ _
    ring
  rw [← mul_sum, hr, hkernel]
  split_ifs <;> simp [hp, mul_comm, mul_left_comm, mul_assoc]

theorem piece_nonunit (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (A : Finset (DirichletCharacter ℂ y)) (hν : ¬Nat.Coprime y ν.natAbs) :
    piece y ν F s A = 0 := by
  have hu : ¬IsUnit (ν : ZMod y) := fun h => hν ((unit_iff y ν).mp h)
  simp [piece, MulChar.map_nonunit _ hu]

theorem piece_tail_split (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (T : ℝ) :
    piece y ν F s (univ.filter (fun χ => T < (χ.conductor : ℝ))) =
      piece y ν F s univ -
        piece y ν F s (univ.filter (fun χ => (χ.conductor : ℝ) ≤ T)) := by
  apply eq_sub_iff_add_eq.mpr
  unfold piece
  rw [← mul_add]
  congr 1
  simpa only [not_lt] using
    sum_filter_add_sum_filter_not (s := (univ : Finset (DirichletCharacter ℂ y)))
      (p := fun χ => T < (χ.conductor : ℝ))
      (f := fun χ => (starRingEnd ℂ) (χ (ν : ZMod y)) * ∑ N ∈ s, F N * χ (N : ZMod y))

theorem chunk_pointwise (X : Dirty.Data) (R M : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) (hR : 0 ≤ R) (hM0 : 0 ≤ M)
    (hM : ∑ N ∈ Icc lo hi, ‖Fb X ξ γ N‖ ≤ M) :
    ‖chunk X R ν ξ γ lo hi j‖ ≤
      2 * M * R * (j + 1).divisors.card / (j + 1).totient := by
  have h := piece_norm (j + 1) ν (Fb X ξ γ) (Icc lo hi)
    (univ.filter (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R)) M hM
  change ‖chunk X R ν ξ γ lo hi j‖ ≤ _ at h
  refine h.trans ?_
  have hc := chunk_card_le (j + 1) R hR
  have hm := mul_le_mul_of_nonneg_left hc hM0
  have hd := div_le_div_of_nonneg_right hm (Nat.cast_nonneg (j + 1).totient)
  exact hd.trans_eq (by ring)

theorem tail_pointwise (X : Dirty.Data) (T M P : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hP0 : 0 ≤ P)
    (hM : ∑ N ∈ Icc lo hi, ‖Fb X ξ γ N‖ ≤ M)
    (hP : Nat.Coprime (j + 1) ν.natAbs →
      ‖∑ N ∈ (Icc lo hi).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((j + 1 : ℕ) : ℤ)]),
        Fb X ξ γ N‖ ≤ P) :
    ‖tail X T ν ξ γ lo hi j‖ ≤ P + M * T * (j + 1).divisors.card / (j + 1).totient := by
  by_cases hc : Nat.Coprime (j + 1) ν.natAbs
  · change ‖piece (j + 1) ν (Fb X ξ γ) (Icc lo hi) _‖ ≤ _
    rw [piece_tail_split, full_piece _ _ _ _ hc]
    refine (norm_sub_le _ _).trans (add_le_add (hP hc) ?_)
    refine (piece_norm _ _ _ _ _ M hM).trans ?_
    have hm := mul_le_mul_of_nonneg_left (low_card_le (j + 1) T hT) hM0
    exact (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)).trans_eq (by ring)
  · change ‖piece (j + 1) ν (Fb X ξ γ) (Icc lo hi) _‖ ≤ _
    rw [piece_nonunit _ _ _ _ _ hc, norm_zero]
    positivity

end
end Conductor907
