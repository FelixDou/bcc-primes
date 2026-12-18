import DirtyT2
namespace Dirty.P268
open Reg
open scoped BigOperators
noncomputable section

theorem joined_symm (D : Setup) (s t : State D) (h : Joined D s t) : Joined D t s := by
  intro i
  change ((grp t ∩ grp s).filter (fun p => D.band p = i)).card = D.J
  rw [Finset.inter_comm]
  exact h i

theorem diff_card (D : Setup) (s t : State D) (h : Joined D s t) (i : Fin D.K) :
    ((grp s \ grp t).filter (fun p => D.band p = i)).card = 1 := by
  have hg := s.2 i
  have hj := h i
  have hh : ((grp s \ grp t).filter (fun p => D.band p = i)) =
      (grp s).filter (fun p => D.band p = i) \
      (grp s ∩ grp t).filter (fun p => D.band p = i) := by
    ext p; simp; tauto
  have he : ((grp s).filter (fun p => D.band p = i)) ∩
      ((grp s ∩ grp t).filter (fun p => D.band p = i)) =
      (grp s ∩ grp t).filter (fun p => D.band p = i) := by
    ext p; simp; tauto
  have hc := Finset.card_sdiff_add_card_inter
    ((grp s).filter (fun p => D.band p = i))
    ((grp s ∩ grp t).filter (fun p => D.band p = i))
  rw [← hh, he] at hc
  change ((grp s).filter (fun p => D.band p = i)).card = D.J + 1 at hg
  omega

noncomputable def diffSite (D : Setup) (s t : State D) (h : Joined D s t) (i : Fin D.K) :
    {p : D.S // p ∈ grp s \ grp t ∧ D.band p = i} := by
  have he : ((grp s \ grp t).filter (fun p => D.band p = i)).Nonempty :=
    Finset.card_pos.1 (by rw [diff_card D s t h i]; omega)
  exact ⟨he.choose, Finset.mem_filter.1 he.choose_spec⟩

abbrev BandChoice (D : Setup) := (i : Fin D.K) → {p : D.S // D.band p = i}
abbrev GroupChoice (D : Setup) (s : State D) :=
  (i : Fin D.K) → {p : D.S // p ∈ grp s ∧ D.band p = i}

noncomputable def arrive (D : Setup) (s t : State D) (h : Joined D s t) : BandChoice D :=
  fun i => ⟨(diffSite D s t h i).1, (diffSite D s t h i).2.2⟩
noncomputable def omitChoice (D : Setup) (s t : State D) (h : Joined D s t) : GroupChoice D t :=
  fun i => ⟨(diffSite D t s (joined_symm D s t h) i).1,
    (Finset.mem_sdiff.1 (diffSite D t s (joined_symm D s t h) i).2.1).1,
    (diffSite D t s (joined_symm D s t h) i).2.2⟩

theorem diff_eq (D : Setup) (s t : State D) (h : Joined D s t) :
    grp s \ grp t = Finset.univ.image (fun i => (arrive D s t h i).1) := by
  ext p
  constructor
  · intro hp
    apply Finset.mem_image.2
    refine ⟨D.band p, Finset.mem_univ _, ?_⟩
    have hone := (diff_card D s t h (D.band p)).le
    have hp' : p ∈ (grp s \ grp t).filter (fun q => D.band q = D.band p) := by simp [hp]
    have hq := (diffSite D s t h (D.band p)).2
    exact Finset.card_le_one.1 hone _ (Finset.mem_filter.2 hq) _ hp'
  · intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact (diffSite D s t h i).2.1

theorem omitChoice_eq (D : Setup) (s t : State D) (h : Joined D s t) :
    grp t \ grp s = Finset.univ.image (fun i => (omitChoice D s t h i).1) :=
  diff_eq D t s (joined_symm D s t h)

theorem group_choice_card (D : Setup) (s : State D) :
    Fintype.card (GroupChoice D s) = (D.J + 1) ^ D.K := by
  rw [Fintype.card_pi]
  have each (i : Fin D.K) : Fintype.card {p : D.S // p ∈ grp s ∧ D.band p = i} = D.J + 1 := by
    let fs := (grp s).filter (fun p => D.band p = i)
    let e : {p : D.S // p ∈ grp s ∧ D.band p = i} ≃ {p : D.S // p ∈ fs} :=
      Equiv.subtypeEquivRight (fun p => by simp [fs])
    have hc : Fintype.card {p : D.S // p ∈ grp s ∧ D.band p = i} = fs.card :=
      (Fintype.card_congr e).trans (Fintype.card_coe fs)
    exact hc.trans (s.2 i)
  simp_rw [each]
  simp
end
end Dirty.P268
