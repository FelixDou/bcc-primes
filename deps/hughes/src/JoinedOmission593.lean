import EndBijRemaining577

namespace Joined593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan

theorem diff_card (X : Data) (G H : Finset (Site X))
    (hG : IsG (setup X) G) (hJ : JoinedG X G H) (i : Fin X.K) :
    ((G \ H).filter (fun q => q.1 = i)).card = 1 := by
  classical
  have hg : (G.filter (fun q => q.1 = i)).card = X.J + 1 := hG i
  have hj := hJ i
  have he : G.filter (fun q => q.1 = i) =
      ((G ∩ H).filter (fun q => q.1 = i)) ∪
      ((G \ H).filter (fun q => q.1 = i)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((G ∩ H).filter (fun q => q.1 = i))
      ((G \ H).filter (fun q => q.1 = i)) := by
    apply Finset.disjoint_left.mpr
    intro q hq hr
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at hq hr
    exact hr.1.2 hq.1.2
  have hc := Finset.card_union_of_disjoint hd
  rw [← he, hg, hj] at hc
  omega

theorem omission_strong (X : Data) (G H : Finset (Site X))
    (hG : IsG (setup X) G) (hJ : JoinedG X G H) :
    IsOmission X G (DprodG X G H) := by
  classical
  have hs : ∀ i : Fin X.K, ∃ q : Site X,
      (G \ H).filter (fun q => q.1 = i) = {q} := by
    intro i
    exact Finset.card_eq_one.mp (diff_card X G H hG hJ i)
  choose o ho using hs
  have hom : ∀ i, o i ∈ G \ H ∧ (o i).1 = i := by
    intro i
    have hm : o i ∈ (G \ H).filter (fun q => q.1 = i) := by
      rw [ho i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hm
  have hi : Finset.univ.image o = G \ H := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (hom i).1
    · intro hq
      have hm : q ∈ (G \ H).filter (fun p => p.1 = q.1) :=
        Finset.mem_filter.mpr ⟨hq, rfl⟩
      rw [ho q.1] at hm
      exact Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, (Finset.mem_singleton.mp hm).symm⟩
  refine ⟨o, ?_, ?_⟩
  · intro i
    exact ⟨(Finset.mem_sdiff.mp (hom i).1).1, (hom i).2⟩
  · have he : G \ Finset.univ.image o = G ∩ H := by
      rw [hi]
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [he]
    rfl

theorem joinedOmission : JoinedOmission := by
  intro X G H hG _hH hJ
  exact omission_strong X G H hG hJ

end Joined593
