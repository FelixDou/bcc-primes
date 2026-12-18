import BoundaryIndices524

set_option backward.isDefEq.respectTransparency false

namespace BoundaryProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem badBoundary : RootEdge487.BadBoundary := by
  intro X k ν c G _hν hY hG hc hP
  let c1 := allCuts (indices1 X G k) (freq1 X G ν) (fun _ => k.Y^(-0.7:ℝ))
  let c2 := allCuts (indices2 X G) (freq2 X G ν) (threshold2 X)
  have hY0 : 0 ≤ k.Y := by linarith
  have hcard1 : (c1.card:ℝ) ≤
      2 * (((X.J:ℝ)+1)^X.K * k.Y^(1/5:ℝ)) *
        (|(ν:ℝ)| * Real.exp ((X.J:ℝ)*H X c)*k.Y^(1/5:ℝ)+1) :=
    all_card _ _ _ _ _ (card_indices1 X G k hG hY0)
      (freq1_bound X G k ν c hG hY0 hP) (by positivity)
  have hcard2 : (c2.card:ℝ) ≤
      2 * (2^X.K * ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X c)) *
        (|(ν:ℝ)| * Real.exp (((X.J:ℝ)+1)*H X c)+1) :=
    all_card _ _ _ _ _ (card_indices2 X G c hG hc hP)
      (freq2_bound X G ν c hG hc hP) (by positivity)
  refine ⟨c1 ∪ c2, ?_, ?_⟩
  · have hu : ((c1 ∪ c2).card:ℝ) ≤ (c1.card:ℝ)+(c2.card:ℝ) :=
      by exact_mod_cast card_union_le c1 c2
    unfold rootBound
    linarith
  · intro r r' hr hr' hav
    have hav1 : Avoid c1 r r' := fun b hb => hav b (mem_union_left c2 hb)
    have hav2 : Avoid c2 r r' := fun b hb => hav b (mem_union_right c1 hb)
    have atom1 (p : Index1 X) (hp : p ∈ indices1 X G k) :
        (k.Y^(-0.7:ℝ) < dZ ((freq1 X G ν p:ℝ)*r) ↔
          k.Y^(-0.7:ℝ) < dZ ((freq1 X G ν p:ℝ)*r')) :=
      (scalar_const _ _ _ _ hr hr' (all_avoid _ _ _ r r' hav1 p hp)).1
    have atom2 (p : Index2 X) (hp : p ∈ indices2 X G) :
        (threshold2 X p ≤ dZ ((freq2 X G ν p:ℝ)*r) ↔
          threshold2 X p ≤ dZ ((freq2 X G ν p:ℝ)*r')) :=
      (scalar_const _ _ _ _ hr hr' (all_avoid _ _ _ r r' hav2 p hp)).2
    have hT1 : Test1r X k G (-(ν:ℝ)*r) ↔ Test1r X k G (-(ν:ℝ)*r') := by
      unfold Test1r
      refine forall_congr' fun d => forall_congr' fun hd => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun ell => forall_congr' fun hel =>
          forall_congr' fun heub => ?_
      obtain ⟨o,ho,hod⟩ := omission_represented X G d hd
      have ht : (ell:ℝ) ≤ k.Y^(1/5:ℝ) := by
        rw [show (1/5:ℝ)=(0.2:ℝ) by norm_num]
        exact heub
      have hp : (o,ell) ∈ indices1 X G k :=
        mem_product.mpr ⟨ho,mem_Icc.mpr ⟨hel,(Nat.le_floor_iff (Real.rpow_nonneg hY0 _)).mpr ht⟩⟩
      have he (t : ℝ) : (ell:ℝ)*d*(-(ν:ℝ)*t) = (freq1 X G ν (o,ell):ℝ)*t := by
        rw [hod]
        unfold freq1
        push_cast
        ring
      rw [he r,he r']
      exact atom1 (o,ell) hp
    have hT2 : Test2r X G (-(ν:ℝ)*r) ↔ Test2r X G (-(ν:ℝ)*r') := by
      unfold Test2r
      refine forall_congr' fun I => forall_congr' fun hI => exists_congr fun E =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
          forall_congr' fun hx => forall_congr' fun _ => forall_congr' fun d =>
            forall_congr' fun d' => forall_congr' fun hd => forall_congr' fun hd' =>
              forall_congr' fun y => forall_congr' fun hy => forall_congr' fun y' =>
                forall_congr' fun hy' => forall_congr' fun _ => ?_
      obtain ⟨o,ho,hod⟩ := omission_represented X G d hd
      obtain ⟨o',ho',hod'⟩ := omission_represented X G d' hd'
      let p : Index2 X := ⟨⟨I,hI⟩,o,o',x,y,y'⟩
      have hp : p ∈ indices2 X G :=
        mem_sigma.mpr ⟨mem_univ _,mem_product.mpr ⟨ho,mem_product.mpr ⟨ho',
          mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hy'⟩⟩⟩⟩⟩
      have he (t : ℝ) :
          ((((d*∏ i,y i:ℕ):ℤ)-((d'*∏ i,y' i:ℕ):ℤ):ℤ):ℝ)*
            (∏ i,x i:ℕ)*(-(ν:ℝ)*t) = (freq2 X G ν p:ℝ)*t := by
        rw [hod,hod']
        dsimp [freq2,rawfreq2,p]
        push_cast
        ring
      simp only [Int.cast_sub] at he
      rw [he r,he r']
      exact atom2 p hp
    exact not_congr (and_congr hT1 hT2)

end BoundaryProof524
