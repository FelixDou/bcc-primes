import DirtyT2
import DirtyDefs

namespace Dirty.CompChoices274
open Reg Count
noncomputable section
open Classical

variable (D : Setup)

def transversal (U : Finset D.S) : Prop :=
  ∀ i : Fin D.K, (U.filter (fun p => D.band p = i)).card = 1

theorem joined_difference (s t : State D) (h : Joined D s t) :
    transversal D (grp s \ grp t) := by
  intro i
  have he : (grp s \ grp t).filter (fun p => D.band p = i) =
      (grp s).filter (fun p => D.band p = i) \
        (grp s ∩ grp t).filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hs : (grp s ∩ grp t).filter (fun p => D.band p = i) ⊆
      (grp s).filter (fun p => D.band p = i) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  have hg : ((grp s).filter (fun p => D.band p = i)).card = D.J + 1 := s.property i
  rw [he, Finset.card_sdiff_of_subset hs, hg, h i]
  omega

/-- A transversal is canonically enumerated by its bands. -/
def bandEquiv (U : Finset D.S) (h : transversal D U) : U ≃ Fin D.K :=
  Equiv.ofBijective (fun p => D.band p.1) (by
    constructor
    · intro p q hpq
      apply Subtype.ext
      have hp : p.1 ∈ U.filter (fun r => D.band r = D.band p.1) := by simp
      have hq : q.1 ∈ U.filter (fun r => D.band r = D.band p.1) := by simp [← hpq]
      exact Finset.card_le_one.mp (le_of_eq (h (D.band p.1))) _ hp _ hq
    · intro i
      have hn : (U.filter (fun r => D.band r = i)).Nonempty :=
        Finset.card_pos.mp (by rw [h i]; decide)
      obtain ⟨p, hp⟩ := hn
      exact ⟨⟨p, (Finset.mem_filter.mp hp).1⟩, (Finset.mem_filter.mp hp).2⟩)

abbrev Arrivals := (i : Fin D.K) → {p : D.S // D.band p = i}
abbrev Omissions (t : State D) :=
  (i : Fin D.K) → {p : D.S // p ∈ grp t ∧ D.band p = i}

def enumerate (U : Finset D.S) (h : transversal D U) : Arrivals D :=
  fun i => ⟨((bandEquiv D U h).symm i).1, (bandEquiv D U h).apply_symm_apply i⟩

theorem enumeration_range (U : Finset D.S) (h : transversal D U) :
    Finset.univ.image (fun i => (enumerate D U h i).1) = U := by
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((bandEquiv D U h).symm i).property
  · intro hp
    refine ⟨D.band p, ?_⟩
    exact congrArg Subtype.val ((bandEquiv D U h).symm_apply_apply ⟨p, hp⟩)

theorem enumeration_product (U : Finset D.S) (h : transversal D U) (w : D.S → ℝ) :
    ∏ p ∈ U, w p = ∏ i, w (enumerate D U h i).1 := by
  calc
    ∏ p ∈ U, w p = ∏ p ∈ Finset.univ.image (fun i => (enumerate D U h i).1), w p := by
      rw [enumeration_range D U h]
    _ = ∏ i, w (enumerate D U h i).1 := by
      apply Finset.prod_image
      intro i _ j _ hij
      have he := congrArg D.band hij
      simpa only [(enumerate D U h i).property, (enumerate D U h j).property] using he

def omission (s t : State D) (h : Joined D s t) : Omissions D t := by
  have hh : Joined D t s := by simpa only [Reg.Joined, Finset.inter_comm] using h
  let a := enumerate D (grp t \ grp s) (joined_difference D t s hh)
  exact fun i => ⟨(a i).1,
    (Finset.mem_sdiff.mp (((bandEquiv D (grp t \ grp s) (joined_difference D t s hh)).symm i).property)).1,
    (a i).property⟩

theorem omission_range (s t : State D) (h : Joined D s t) :
    Finset.univ.image (fun i => (omission D s t h i).1) = grp t \ grp s :=
  enumeration_range D _ _

theorem omission_card (t : State D) :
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

variable (X : Data)

theorem V_positive_or_zero (i : Fin X.K) : 0 ≤ Vb X i :=
  Finset.sum_nonneg (fun p _ => by positivity)

theorem nu_ge_zero (p : Site X) : 0 ≤ nu (setup X) p := by
  exact inv_nonneg.mpr (mul_nonneg (V_positive_or_zero X _) (Nat.cast_nonneg _))

theorem site_card (p : Site X) : n (setup X) p = p.2.1 + 1 := by
  letI : NeZero p.2.1 := ⟨(Finset.mem_filter.mp p.2.2).2.ne_zero⟩
  change Fintype.card (Option (ZMod p.2.1)) = _
  simp only [Fintype.card_option, ZMod.card]

theorem mass_one_band (i : Fin X.K) :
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
  have hv := V_positive_or_zero X i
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

theorem arrival_mass : (∑ b : Arrivals (setup X), ∏ i, nu (setup X) (b i).1) ≤ 1 := by
  rw [← Fintype.prod_sum (fun i (p : {p : (setup X).S // (setup X).band p = i}) => nu (setup X) p.1)]
  apply Finset.prod_le_one₀
  · intro i _
    exact Finset.sum_nonneg (fun p _ => nu_ge_zero X p.1)
  · intro i _
    exact mass_one_band X i

end
end Dirty.CompChoices274
