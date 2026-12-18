import Weight314Factor

namespace B2Weight314
open Reg Count Dirty
noncomputable section
open Classical
set_option maxHeartbeats 1200000

/-- Summing a constant over the sites of E in one band uses at most E.card terms. -/
theorem masked_sum_le (D : Setup) (i : Fin D.K) (E : Finset D.S) (a : ℝ)
    (ha : 0 ≤ a) :
    (∑ p : {p : D.S // D.band p = i}, if p.1 ∈ E then a else 0) ≤
      (E.card : ℝ) * a := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : D.S => D.band p = i))
    (by simp) (fun p : D.S => if p ∈ E then a else 0)]
  calc
    (∑ p ∈ Finset.univ.filter (fun p : D.S => D.band p = i), if p ∈ E then a else 0) =
        ∑ p ∈ (Finset.univ.filter (fun p : D.S => D.band p = i)).filter (fun p => p ∈ E), a := by
      conv_rhs => rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ E, a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro p _ _
        exact ha
    _ = _ := by simp [nsmul_eq_mul]

theorem localWeight_nonneg (D : Setup) (I : Finset (Fin D.K))
    (E : Finset D.S) (hV : ∀ i, 0 ≤ D.V i) (hnu : ∀ p, 0 ≤ nu D p)
    (i : Fin D.K) (p : {p : D.S // D.band p = i}) :
    0 ≤ localWeight D I E i p := by
  by_cases hi : i ∈ I
  · by_cases hp : p.1 ∈ E
    · simpa only [localWeight, if_pos hi, if_pos hp] using inv_nonneg.mpr (hV i)
    · simp only [localWeight, if_pos hi, if_neg hp, le_refl]
  · simpa only [localWeight, if_neg hi] using hnu p.1

theorem local_sum_le (D : Setup) (v0 : ℝ) (B : ℕ) (I : Finset (Fin D.K))
    (E : Finset D.S) (hv0 : 0 < v0) (hv : ∀ i, v0 ≤ D.V i)
    (hE : E.card ≤ B) (hB : (1 : ℝ) ≤ B)
    (hmass : ∀ i, (∑ p : {p : D.S // D.band p = i}, nu D p.1) ≤ 1)
    (i : Fin D.K) :
    (∑ p, localWeight D I E i p) ≤ (B : ℝ) * max 1 v0⁻¹ := by
  by_cases hi : i ∈ I
  · simp only [localWeight, if_pos hi]
    calc
      _ ≤ (E.card : ℝ) * (D.V i)⁻¹ :=
        masked_sum_le D i E _ (inv_nonneg.mpr (le_trans hv0.le (hv i)))
      _ ≤ (B : ℝ) * v0⁻¹ := by
        apply mul_le_mul (by exact_mod_cast hE)
        · exact (inv_le_inv₀ (lt_of_lt_of_le hv0 (hv i)) hv0).mpr (hv i)
        · exact inv_nonneg.mpr (le_trans hv0.le (hv i))
        · exact Nat.cast_nonneg B
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg B)
  · simp only [localWeight, if_neg hi]
    calc
      _ ≤ 1 := hmass i
      _ ≤ _ := by
        simpa only [one_mul] using
          (mul_le_mul hB (le_max_left (1 : ℝ) v0⁻¹) zero_le_one (Nat.cast_nonneg B))

theorem weight_bound (D : Setup) (v0 : ℝ) (B : ℕ) (I : Finset (Fin D.K))
    (E : Finset D.S) (t : State D)
    (hv0 : 0 < v0) (hv : ∀ i, v0 ≤ D.V i) (hE : E.card ≤ B) (hI : I.Nonempty)
    (hnu : ∀ p, 0 ≤ nu D p)
    (hmass : ∀ i, (∑ p : {p : D.S // D.band p = i}, nu D p.1) ≤ 1) :
    (∑ c : Omissions D t × Arrivals D,
      if ∀ i ∈ I, (c.2 i).1 ∈ E then
        (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ I, (D.V i)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu D (c.2 i).1
      else 0) ≤ (B : ℝ) ^ D.K * (max 1 v0⁻¹) ^ D.K := by
  rw [sum_factorization]
  by_cases hB : B = 0
  · have hEmpty : E = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨i, hi⟩ := hI
    have hzero : (∑ p, localWeight D I E i p) = 0 := by
      simp [localWeight, hi, hEmpty]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    positivity
  · have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hB)
    calc
      _ ≤ ∏ _i : Fin D.K, (B : ℝ) * max 1 v0⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Finset.sum_nonneg
            (fun p _ => localWeight_nonneg D I E (fun j => le_trans hv0.le (hv j)) hnu i p)
        · intro i _
          exact local_sum_le D v0 B I E hv0 hv hE hB1 hmass i
      _ = _ := by simp [mul_pow]

end
end B2Weight314
