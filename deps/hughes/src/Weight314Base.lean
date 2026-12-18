import B2Pieces

namespace B2Weight314
open Reg Count Dirty
noncomputable section
open Classical

abbrev Arrivals (D : Setup) := (i : Fin D.K) → {p : D.S // D.band p = i}
abbrev Omissions (D : Setup) (t : State D) :=
  (i : Fin D.K) → {p : D.S // p ∈ grp t ∧ D.band p = i}

theorem omission_card (D : Setup) (t : State D) :
    Fintype.card (Omissions D t) = (D.J + 1) ^ D.K := by
  rw [Fintype.card_pi]
  have hi (i : Fin D.K) : Fintype.card {p : D.S // p ∈ grp t ∧ D.band p = i} = D.J + 1 := by
    let e : {p : D.S // p ∈ grp t ∧ D.band p = i} ≃
        {p : D.S // p ∈ (grp t).filter (fun p => D.band p = i)} :=
      Equiv.subtypeEquivRight (fun p => by simp only [Finset.mem_filter])
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact t.property i
  simp_rw [hi]
  simp

theorem V_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i :=
  Finset.sum_nonneg (fun p _ => by positivity)

theorem nu_nonneg (X : Data) (p : Site X) : 0 ≤ nu (setup X) p := by
  exact inv_nonneg.mpr (mul_nonneg (V_nonneg X _) (Nat.cast_nonneg _))

theorem site_card (X : Data) (p : Site X) : n (setup X) p = p.2.1 + 1 := by
  letI : NeZero p.2.1 := ⟨(Finset.mem_filter.mp p.2.2).2.ne_zero⟩
  change Fintype.card (Option (ZMod p.2.1)) = _
  simp only [Fintype.card_option, ZMod.card]

theorem mass_one_band (X : Data) (i : Fin X.K) :
    ∑ p : {p : Site X // p.1 = i}, nu (setup X) p.1 ≤ 1 := by
  let e : {p : Site X // p.1 = i} ≃ (P X i) :=
    { toFun := fun p => by rcases p with ⟨⟨j,p⟩, h⟩; dsimp at h; subst j; exact p
      invFun := fun p => ⟨⟨i,p⟩, rfl⟩
      left_inv := by rintro ⟨⟨j,p⟩,h⟩; dsimp at h; subst j; rfl
      right_inv := by intro p; rfl }
  have he := e.sum_comp (fun p : P X i => (Vb X i * ((p.1 : ℝ) + 1))⁻¹)
  have hn (p : {p : Site X // p.1 = i}) :
      nu (setup X) p.1 = (Vb X i * (((e p).1 : ℝ) + 1))⁻¹ := by
    rcases p with ⟨⟨j,p⟩,h⟩
    dsimp at h
    subst j
    change (Vb X i * (n (setup X) ⟨i,p⟩ : ℝ))⁻¹ = _
    rw [site_card]
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  simp_rw [hn]
  rw [he]
  rw [← Finset.sum_subtype (P X i) (by simp) (fun p : ℕ => (Vb X i * ((p : ℝ) + 1))⁻¹)]
  have hv := V_nonneg X i
  calc ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹
      ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [mul_inv]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv)
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        simpa only [one_div] using (inv_le_inv₀ (by positivity : (0 : ℝ) < p + 1) hp0).mpr (by linarith)
    _ = (Vb X i)⁻¹ * Vb X i := by rw [← Finset.mul_sum]; rfl
    _ ≤ 1 := by by_cases hh : Vb X i = 0 <;> simp [hh]

end
end B2Weight314
