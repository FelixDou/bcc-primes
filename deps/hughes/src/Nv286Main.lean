import Nv286Entry

/-! unit. Active non-vacuity of the raw bound, using the n34 data and Good proofs.
The chosen column is the transpose of n44's column: its omission products are 211 and 223.
Both yield Z = 1 and separation distance 1/2. -/

namespace Dirty.Nv286

open Reg Count

/-- Every register weight is strictly positive, for an arbitrary frozen Setup. -/
theorem gw_pos (D : Setup) (q : Quad D) : 0 < gw D q := by
  apply Finset.prod_pos
  intro p _
  apply inv_pos.2
  apply Real.sqrt_pos.2
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (D.L p))

/-- One nonzero entry forces a positive weighted column sum. This avoids expanding QuadB. -/
theorem colW_pos_of_entry (D : Setup) {B : ℕ}
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (s t : QuadB D B) (hne : M s t ≠ 0) :
    0 < colW D M t := by
  have hpos : 0 < ‖M s t‖ * (gw D s.1 / gw D t.1) :=
    mul_pos (norm_pos_iff.2 hne) (div_pos (gw_pos D s.1) (gw_pos D t.1))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun r : QuadB D B => ‖M r t‖ * (gw D r.1 / gw D t.1))
    (fun r _ => mul_nonneg (norm_nonneg _) (div_nonneg (gw_pos D r.1).le (gw_pos D t.1).le))
    (Finset.mem_univ s))

theorem colW_ne :
    colW (setup X0) (MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kRaw X0 k0))
      {i0} {i0} 1) qbT ≠ 0 :=
  (colW_pos_of_entry (setup X0) _ qbS qbT entry_ne).ne'

theorem all_in_mask (i : Fin X0.K) : i ∈ ({i0} : Finset (Fin X0.K)) :=
  Finset.mem_singleton.2 (fin_eq i i0)

theorem ones_tf : (fun _ : Fin X0.K => 1) ∈ TfTuples X0 {i0} := by
  apply Fintype.mem_piFinset.2
  intro i
  simp only [all_in_mask i, ite_true, Finset.mem_singleton]

theorem ones_z (hI : ({i0} : Finset (Fin X0.K)).Nonempty) :
    (fun _ : Fin X0.K => 1) ∈ ZTuples X0 {i0} (({i0} : Finset (Fin X0.K)).max' hI) := by
  apply Fintype.mem_piFinset.2
  intro i
  have hne : ¬ (i ∈ ({i0} : Finset (Fin X0.K)) ∧ i ≠ ({i0} : Finset (Fin X0.K)).max' hI) :=
    fun h => h.2 (fin_eq _ _)
  rw [if_neg hne]
  exact Finset.mem_singleton.2 rfl


/-- No admissible exceptional set contains the sole tuple, since its weight is 1. -/
theorem admissible_misses (hI : ({i0} : Finset (Fin X0.K)).Nonempty) :
    ∀ E ⊆ TfTuples X0 {i0},
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ ({i0} : Finset (Fin X0.K))),
        ((x i : ℝ) * Vb X0 i)⁻¹) ≤
          Real.exp (-(X0.w (({i0} : Finset (Fin X0.K)).max' hI)) / 4) →
      ∃ x ∈ TfTuples X0 {i0}, x ∉ E := by
  intro E _ hmass
  refine ⟨fun _ => 1, ones_tf, ?_⟩
  intro hx
  have hfilter : Finset.univ.filter (fun i : Fin X0.K => i ∉ ({i0} : Finset (Fin X0.K))) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro i _ hi
    exact hi (all_in_mask i)
  rw [hfilter] at hmass
  simp only [Finset.prod_empty] at hmass
  have hge : (1:ℝ) ≤ ∑ _x ∈ E, (1:ℝ) :=
    Finset.single_le_sum (f := fun _ : Fin X0.K → ℕ => (1:ℝ)) (fun _ _ => zero_le_one) hx
  have he : Real.exp (-(X0.w (({i0} : Finset (Fin X0.K)).max' hI)) / 4) < 1 := by
    rw [Real.exp_lt_one_iff]
    change -(Real.log (200:ℝ)) / 4 < 0
    have := Real.log_pos (by norm_num : (1:ℝ) < 200)
    linarith
  exact (not_lt_of_ge (hge.trans hmass)) he

/-- Either element of a two-site group is an omission product, by removing the other. -/
theorem omission_left (G : Finset (Site X0)) (a b : Site X0) (hab : a ≠ b)
    (hG : ∀ q, q ∈ G ↔ q = a ∨ q = b) : IsOmission X0 G (val a) := by
  refine ⟨fun _ => b, ?_, ?_⟩
  · intro i
    exact ⟨(hG b).2 (Or.inr rfl), fin_eq _ _⟩
  · have himg : Finset.univ.image (fun _ : Fin X0.K => b) = {b} := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨i0, rfl⟩
    rw [himg]
    have hsd : G \ {b} = {a} := by
      ext q
      simp only [Finset.mem_sdiff, hG, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hne⟩
        · exact h
        · exact False.elim (hne h)
      · rintro rfl; exact ⟨Or.inl rfl, hab⟩
    rw [hsd, Finset.prod_singleton]

theorem omission_T211 : IsOmission X0 (grp stT) 211 :=
  omission_left _ s211 s223 s211_ne_s223 memGt

theorem omission_T223 : IsOmission X0 (grp stT) 223 :=
  omission_left _ s223 s211 (fun h => s211_ne_s223 h.symm)
    (fun q => (memGt q).trans or_comm)

theorem eta_le (x : ℝ) : |k0.η x| ≤ 1 := by
  show |(1:ℝ)| ≤ 1
  norm_num

theorem psi_le (x : ℝ) : |k0.ψ1 x| ≤ 1 := by
  show |(if |x| ≤ 4 then (1:ℝ) else 0)| ≤ 1
  split_ifs <;> norm_num

/-- The unchanged frozen active-separation non-vacuity proposition. -/
theorem t3NonVacSep : Dirty.T3NonVacSep := by
  refine ⟨X0, k0, 200, 1/100, 1, 1, bandHyp, by norm_num, ?_, by norm_num,
    fun _ => le_refl _, eta_le, psi_le, {i0}, {i0}, Finset.singleton_nonempty i0,
    1, qbT, good_T, admissible_misses _, ?_, colW_ne⟩
  · intro i
    rw [Vb_eq]
    norm_num
  · refine ⟨211, 223, omission_T211, omission_T223,
      fun _ => 1, ones_z _, fun _ => 1, ones_z _, ?_⟩
    norm_num


end Dirty.Nv286
