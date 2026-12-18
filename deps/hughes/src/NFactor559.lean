import RegDefs

/-!
# The sum over `G` with `IsG` factorizes over the bands
-/

namespace PairNorm559

open Reg Finset

variable (D : Setup)

/-- If `x j ⊆ P_j` for every band `j`, the part of `⋃_j x j` in band `i` is `x i`. -/
theorem filter_biUnion_band (x : Fin D.K → Finset D.S)
    (hx : ∀ j, x j ⊆ univ.filter (fun p => D.band p = j)) (i : Fin D.K) :
    (univ.biUnion x).filter (fun p => D.band p = i) = x i := by
  ext p
  simp only [mem_filter, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, hb⟩
    have hbj : D.band p = j := (mem_filter.mp (hx j hj)).2
    rw [← hb, hbj]
    exact hj
  · intro hp
    exact ⟨⟨i, hp⟩, (mem_filter.mp (hx i hp)).2⟩

/-- `∑_{G : IsG} ∏_i f_i(G_i) = ∏_i ∑_{T ⊆ P_i, |T| = J+1} f_i(T)`. -/
theorem sum_isG_prod {M : Type*} [CommSemiring M] (f : Fin D.K → Finset D.S → M) :
    ∑ G ∈ univ.filter (IsG D), ∏ i, f i (G.filter (fun p => D.band p = i)) =
      ∏ i, ∑ T ∈ (univ.filter (fun p => D.band p = i)).powersetCard (D.J + 1), f i T := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun G i => G.filter (fun p => D.band p = i)) (fun x => univ.biUnion x)
    ?_ ?_ ?_ ?_ ?_
  · intro G hG
    have hG' : IsG D G := (mem_filter.mp hG).2
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_powersetCard]
    exact ⟨filter_subset_filter _ (subset_univ G), hG' i⟩
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hsub : ∀ j, x j ⊆ univ.filter (fun p => D.band p = j) :=
      fun j => (mem_powersetCard.mp (hx j)).1
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    intro i
    rw [filter_biUnion_band D x hsub i]
    exact (mem_powersetCard.mp (hx i)).2
  · intro G _
    ext p
    simp
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hsub : ∀ j, x j ⊆ univ.filter (fun p => D.band p = j) :=
      fun j => (mem_powersetCard.mp (hx j)).1
    funext i
    exact filter_biUnion_band D x hsub i
  · intro G _
    rfl

end PairNorm559
