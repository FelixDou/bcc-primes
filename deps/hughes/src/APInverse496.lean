import APBound496

namespace APInverse496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479
open APBase496 APGood496 APWalk496 APPairs496 APLift496 APBound496
set_option backward.isDefEq.respectTransparency false

lemma covers_nonzero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (R : ℕ) (hR : 1 ≤ R) (hbound : PathBoundAt ν k A B T R)
    (a : Fin (2*R+1) → AState X A B) (ha : a ∈ walks (AState X A B) R)
    (haw : walkW (AAnu X k L A0 ν A B) R a ≠ 0) :
    ∃ v : Pair X k ν A B T R, pairState X k ν A B T R hA hB hband v = a := by
  have hn := walk_nonzero X k L A0 ν hν A B R hR a haw
  obtain ⟨z,hz,hz0,he⟩ := path_lift X ν hν A B hA R a hn.2.2
  have hbox := lift_bound X k L A0 ν hν hk A B T hA hB hband R hR hbound a haw z hz hz0 he
  have ht := lifted_tests X k ν A B hA hB R a hn.1 hband z hz he
  have ha' := (Finset.mem_filter.mp ha).2
  let p : PathV X R := fun j => (z j,grpA (a j))
  have hp : p ∈ closedPaths X ν T R := by
    apply (closed_mem X ν T R p).mpr
    refine ⟨?_,hz0,?_,hn.2.1⟩
    · intro j
      exact (node_mem X ν T (p j)).mpr ⟨hbox j,hz j,(a j).2.1⟩
    · apply Prod.ext
      · apply image_inj ν (posA (a 0)) hν (box_primitive (a 0).1.1.2)
          (box_pos hA (a 0).1.1.2)
        change image ν (posA (a 0)) (z (Fin.last (2*R))) = image ν (posA (a 0)) (z 0)
        rw [he,he,ha']
      · exact congrArg grpA ha'
  let v : Pair X k ν A B T R :=
    ⟨(p,posA (a 0)),(pair_mem X k ν A B T R _).mpr ⟨hp,(a 0).1.1.2,ht⟩⟩
  refine ⟨v,?_⟩
  funext j
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact he j
  · rfl

lemma pair_sum_walks (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (R : ℕ) (hR : 1 ≤ R) (hbound : PathBoundAt ν k A B T R) :
    (∑ v : Pair X k ν A B T R, pathW X k R v.1.1) =
      ∑ a ∈ walks (AState X A B) R, walkW (AAnu X k L A0 ν A B) R a := by
  apply Finset.sum_bij_ne_zero
    (fun v _ _ => pairState X k ν A B T R hA hB hband v)
  · intro v hv hne
    exact pair_walk X k ν A B T R hA hB hband v
  · intro v hv hv' w hw hw' he
    exact pair_inj X k ν A B T R hA hB hband hν he
  · intro a ha haw
    obtain ⟨v,hv⟩ := covers_nonzero X k L A0 ν hν hk A B T hA hB hband R hR hbound a ha haw
    refine ⟨v,Finset.mem_univ _,?_,hv⟩
    rw [← pair_weight X k ν A B T R hA hB hband L A0 hν hk v,hv]
    exact haw
  · intro v hv hv'
    exact (pair_weight X k ν A B T R hA hB hband L A0 hν hk v).symm

lemma pair_sum_counts (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) :
    (∑ v : Pair X k ν A B T R, pathW X k R v.1.1) =
      ∑ p ∈ closedPaths X ν T R, pathW X k R p * (Ncount X k ν A B R p : ℂ) := by
  change (∑ v : ↥(pairSet X k ν A B T R),
    (fun t : PathV X R × Vec => pathW X k R t.1) (v : PathV X R × Vec)) = _
  have hc := Finset.sum_coe_sort (pairSet X k ν A B T R)
    (fun v : PathV X R × Vec => pathW X k R v.1)
  rw [hc]
  unfold pairSet
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  change (∑ Q ∈ boxPts A B, if
    Vcond X k ν A B R p ((Q.1 : ℝ)/A, (Q.2 : ℝ)/B, (cOf Q : ℝ)/Q.1) ∧ LineCond X ν R p Q
    then pathW X k R p else 0) = _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp only [Ncount,mul_comm]

end APInverse496
