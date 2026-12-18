import TypeIPlan

namespace TypeIPricing888

open Classical Finset DirichletCharacter

noncomputable section

theorem conjugate_eval_of_unit {y : ℕ} (χ : DirichletCharacter ℂ y)
    {a : ZMod y} (ha : IsUnit a) :
    (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
  have hinv : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit _ ha, map_one]
  have hi : χ a⁻¹ = (χ a)⁻¹ := eq_inv_of_mul_eq_one_left hinv
  rw [hi]
  exact (Complex.inv_eq_conj (χ.unit_norm_eq_one ha.unit)).symm

theorem conjugate_kernel (y : ℕ) (hy : 1 ≤ y) (a b : ZMod y)
    (ha : IsUnit a) :
    ∑ χ : DirichletCharacter ℂ y, (starRingEnd ℂ) (χ a) * χ b =
      if a = b then (y.totient : ℂ) else 0 := by
  let : NeZero y := ⟨by omega⟩
  simp_rw [conjugate_eval_of_unit _ ha]
  exact sum_char_inv_mul_char_eq ℂ ha b

theorem normalized_kernel (y : ℕ) (hy : 1 ≤ y) (a b : ZMod y)
    (ha : IsUnit a) :
    (y.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ y, (starRingEnd ℂ) (χ a) * χ b =
        if a = b then 1 else 0 := by
  rw [conjugate_kernel y hy a b ha]
  have ht : (y.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hy).ne'
  split_ifs <;> simp [ht]

theorem progression_characters (y : ℕ) (hy : 1 ≤ y) (ν : ℤ)
    (hν : Nat.Coprime y ν.natAbs) (s : Finset ℕ) (a : ℕ → ℂ) :
    ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), a N =
      (y.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ y,
        (starRingEnd ℂ) (χ (ν : ZMod y)) * ∑ N ∈ s, a N * χ (N : ZMod y) := by
  have hu : IsUnit (ν : ZMod y) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hν
  calc
    _ = ∑ N ∈ s, a N * if (ν : ZMod y) = (N : ZMod y) then 1 else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro N _
      have he : (N : ℤ) ≡ ν [ZMOD (y : ℤ)] ↔ (ν : ZMod y) = (N : ZMod y) := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp only [Int.cast_natCast, eq_comm]
      simp [he]
    _ = ∑ N ∈ s, a N * ((y.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ y,
          (starRingEnd ℂ) (χ (ν : ZMod y)) * χ (N : ZMod y)) := by
      apply Finset.sum_congr rfl
      intro N _
      rw [normalized_kernel y hy _ _ hu]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro N _
      ring


end

end TypeIPricing888
