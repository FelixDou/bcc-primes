import RootPathClassMap479

namespace RootPathClassMap503
open Reg Count Dirty Engine EngineRoot Matrix RootDecomp479

/-- Membership records exactly one occurrence, without band separation. -/
theorem occurs_iff (X : Data) (R : ℕ) (p : PathV X R) (q : ℕ) :
    q ∈ primesOf X R p ↔
      ∃ j : Fin (2 * R + 1), ∃ t ∈ (p j).2, val t = q := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨t, ht, hv⟩
    rcases Finset.mem_biUnion.mp ht with ⟨j, _, hj⟩
    exact ⟨j, t, hj, hv⟩
  · rintro ⟨j, t, ht, hv⟩
    exact Finset.mem_image.mpr
      ⟨t, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ht⟩, hv⟩

/-- The chosen line equals the line at any occurrence of that site. -/
theorem lambda_at (X : Data) (R : ℕ) (p : PathV X R)
    (hinj : Function.Injective (val (X := X))) (hc : Coherent X R p)
    (j : Fin (2 * R + 1)) (t : Site X) (ht : t ∈ (p j).2) :
    lambdaOf X R p (val t) = lineP (val t) (p j).1 := by
  classical
  have ho : ∃ i : Fin (2 * R + 1), ∃ s ∈ (p i).2, val s = val t :=
    ⟨j, t, ht, rfl⟩
  unfold lambdaOf
  rw [dite_eq_left ho]
  obtain ⟨s, hs, hv⟩ := Classical.choose_spec ho
  have heq : s = t := hinj hv
  subst s
  exact hc (Classical.choose ho) j t hs ht

/-- This direction has no coherence or injectivity premise. -/
theorem primewise_of_lineCond (X : Data) (ν : ℤ) (R : ℕ) (p : PathV X R)
    (Q : Vec) (h : LineCond X ν R p Q) :
    ∀ q ∈ primesOf X R p, ellP q ν Q.1 (cOf Q) = lambdaOf X R p q := by
  classical
  intro q hq
  have ho := (occurs_iff X R p q).mp hq
  unfold lambdaOf
  rw [dite_eq_left ho]
  obtain ⟨t, ht, hv⟩ := Classical.choose_spec ho
  subst q
  exact h (Classical.choose ho) t ht

/-- One root satisfying every site equation forces site coherence. -/
theorem coherent_of_lineCond (X : Data) (ν : ℤ) (R : ℕ) (p : PathV X R)
    (Q : Vec) (h : LineCond X ν R p Q) : Coherent X R p := by
  intro j j' t ht ht'
  exact (h j t ht).symm.trans (h j' t ht')

/-- All frozen quantifiers, including R=0 and arbitrary real A,B, are retained. -/
theorem target : RootDecomp479.PathClassMap := by
  classical
  constructor
  · intro X ν R p hinj hc Q
    constructor
    · exact primewise_of_lineCond X ν R p Q
    · intro h j t ht
      have hmem : val t ∈ primesOf X R p :=
        (occurs_iff X R p (val t)).mpr ⟨j, t, ht, rfl⟩
      exact (h (val t) hmem).trans (lambda_at X R p hinj hc j t ht)
  · intro X k ν A B R p hnc
    unfold Ncount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Q hQ
    exact hnc (coherent_of_lineCond X ν R p Q (Finset.mem_filter.mp hQ).2.2)

end RootPathClassMap503
