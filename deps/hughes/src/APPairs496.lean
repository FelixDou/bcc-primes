import APWalk496

namespace APPairs496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 APBase496 APGood496 APWalk496

set_option backward.isDefEq.respectTransparency false

lemma node_mem (X : Data) (ν : ℤ) (T : ℝ) (v : Vec × Finset (Site X)) :
    v ∈ nodeSet X ν T ↔ v.1 ∈ boxT T ∧ Cnu ν v.1 ∧ IsG (setup X) v.2 := by
  simp only [nodeSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and, and_assoc]

lemma closed_mem (X : Data) (ν : ℤ) (T : ℝ) (R : ℕ) (p : PathV X R) :
    p ∈ closedPaths X ν T R ↔
      (∀ j, p j ∈ nodeSet X ν T) ∧ (p 0).1 = e1 ∧
        p (Fin.last (2*R)) = p 0 ∧
        ∀ j : Fin (2*R), JoinedG X (p j.castSucc).2 (p j.succ).2 := by
  simp only [closedPaths, Finset.mem_filter, Fintype.mem_piFinset]

noncomputable def pairSet (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) :
    Finset (PathV X R × Vec) :=
  ((closedPaths X ν T R) ×ˢ boxPts A B).filter (fun v =>
    Vcond X k ν A B R v.1 ((v.2.1 : ℝ)/A, (v.2.2 : ℝ)/B, (cOf v.2 : ℝ)/v.2.1) ∧
      LineCond X ν R v.1 v.2)

abbrev Pair (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) :=
  ↥(pairSet X k ν A B T R)

lemma pair_mem (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ)
    (v : PathV X R × Vec) : v ∈ pairSet X k ν A B T R ↔
    v.1 ∈ closedPaths X ν T R ∧ v.2 ∈ boxPts A B ∧
      Vcond X k ν A B R v.1 ((v.2.1 : ℝ)/A, (v.2.2 : ℝ)/B, (cOf v.2 : ℝ)/v.2.1) ∧
      LineCond X ν R v.1 v.2 := by
  simp only [pairSet, Finset.mem_filter, Finset.mem_product]
  tauto

variable (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ)
  (hA : 0 < A) (hB : 0 < B)
  (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)

include hA hB in
lemma pair_image_box (v : Pair X k ν A B T R) (j : Fin (2*R+1)) :
    image ν v.1.2 (v.1.1 j).1 ∈ boxPts A B := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hn := (node_mem X ν T _).mp (((closed_mem X ν T R _).mp hv.1).1 j)
  have hu := box_pos hA hv.2.1
  apply (box_mem A B _).mpr
  refine ⟨image_primitive ν v.1.2 _ (box_primitive hv.2.1) hu hn.2.1, ?_⟩
  have hi := (hv.2.2.1 j).1
  rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) v.1.2
    (box_primitive hv.2.1) hu] at hi
  exact hi

noncomputable def pairState (v : Pair X k ν A B T R) (j : Fin (2*R+1)) : AState X A B := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hn := (node_mem X ν T _).mp (((closed_mem X ν T R _).mp hv.1).1 j)
  refine ⟨(⟨image ν v.1.2 (v.1.1 j).1,pair_image_box X k ν A B T R hA hB v j⟩,
    (v.1.1 j).2),hn.2.2,?_⟩
  intro q hq
  exact (image_line X ν hband v.1.2 (v.1.1 j).1 (box_primitive hv.2.1)
    (box_pos hA hv.2.1) hn.2.1.1 q).mpr (hv.2.2.2 j q hq)

lemma pairState_pos (v : Pair X k ν A B T R) (j : Fin (2*R+1)) :
    posA (pairState X k ν A B T R hA hB hband v j) = image ν v.1.2 (v.1.1 j).1 := rfl

lemma pairState_grp (v : Pair X k ν A B T R) (j : Fin (2*R+1)) :
    grpA (pairState X k ν A B T R hA hB hband v j) = (v.1.1 j).2 := rfl

lemma pairState_zero (v : Pair X k ν A B T R) :
    posA (pairState X k ν A B T R hA hB hband v 0) = v.1.2 := by
  rw [pairState_pos]
  have hp := (pair_mem X k ν A B T R v.1).mp v.2
  rw [((closed_mem X ν T R _).mp hp.1).2.1, image_e1]

lemma pair_walk (v : Pair X k ν A B T R) :
    pairState X k ν A B T R hA hB hband v ∈ walks (AState X A B) R := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hc := ((closed_mem X ν T R _).mp hv.1).2.2.1
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change image ν v.1.2 (v.1.1 (Fin.last (2*R))).1 = image ν v.1.2 (v.1.1 0).1
    rw [hc]
  · change (v.1.1 (Fin.last (2*R))).2 = (v.1.1 0).2
    rw [hc]

lemma pair_inj (hν : ν ≠ 0) :
    Function.Injective (pairState X k ν A B T R hA hB hband) := by
  intro v w he
  have hQ : v.1.2 = w.1.2 := by
    simpa only [pairState_zero X k ν A B T R hA hB hband] using
      congrArg (fun a => posA (a 0)) he
  apply Subtype.ext
  apply Prod.ext
  · funext j
    apply Prod.ext
    · have hv := (pair_mem X k ν A B T R v.1).mp v.2
      apply image_inj ν v.1.2 hν (box_primitive hv.2.1) (box_pos hA hv.2.1)
      have hp := congrArg (fun a => posA (a j)) he
      simp only [pairState_pos] at hp
      rwa [← hQ] at hp
    · exact congrArg (fun a => grpA (a j)) he
  · exact hQ

lemma pair_good (v : Pair X k ν A B T R) (j : Fin (2*R+1)) :
    GoodA X k ν (posA (pairState X k ν A B T R hA hB hband v j))
      (grpA (pairState X k ν A B T R hA hB hband v j)) := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hn := (node_mem X ν T _).mp (((closed_mem X ν T R _).mp hv.1).1 j)
  apply (good_image X k _ ν v.1.2 _ (box_primitive hv.2.1) (box_pos hA hv.2.1) hn.2.1
    (box_pos hA (pair_image_box X k ν A B T R hA hB v j))).mpr
  exact (hv.2.2.1 j).2

lemma pair_weight (L A0 : ℝ) (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y)
    (v : Pair X k ν A B T R) :
    walkW (AAnu X k L A0 ν A B) R (pairState X k ν A B T R hA hB hband v) =
      pathW X k R v.1.1 := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hj := ((closed_mem X ν T R _).mp hv.1).2.2.2
  have he (i j : Fin (2*R+1)) (hij : JoinedG X (v.1.1 i).2 (v.1.1 j).2) :
      AAnu X k L A0 ν A B
        (pairState X k ν A B T R hA hB hband v i)
        (pairState X k ν A B T R hA hB hband v j) =
      stepW X k (v.1.1 i).1 (v.1.1 j).1 (v.1.1 i).2 (v.1.1 j).2 := by
    rw [AAnu_entry X k L A0 ν A B _ _
      ⟨pair_good X k ν A B T R hA hB hband v i,pair_good X k ν A B T R hA hB hband v j⟩ hij]
    exact kernel_image X k L A0 ν hν hk hband v.1.2 (box_primitive hv.2.1)
      (box_pos hA hv.2.1) _ _ _ _
  unfold walkW pathW
  apply Finset.prod_congr rfl
  intro j hj'
  by_cases hp : (j : ℕ)%2=0
  · rw [if_pos hp,if_pos hp,he _ _ (hj j)]
  · rw [if_neg hp,if_neg hp,he _ _ ((joined_symm X _ _).mp (hj j))]

end APPairs496
