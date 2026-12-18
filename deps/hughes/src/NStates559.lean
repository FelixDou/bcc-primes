import NCount559

set_option backward.isDefEq.respectTransparency false
namespace PairNorm559
open Reg Count Dirty Engine EngineRoot Finset
open Classical

lemma fiber_card (X : Data) (A B : ℝ) (G : Finset (Site X))
    (hG : G ∈ lists X) :
    ((univ : Finset (AState X A B)).filter (fun x => grpA x = G)).card =
      (pts X A B G).card := by
  have hG' : IsG (setup X) G := (mem_filter.mp hG).2
  apply card_bij (fun x _ => posA x)
  · intro x hx
    have hg := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨x.1.1.property, ?_⟩
    intro q hq
    apply x.property.2 q
    change q ∈ grpA x
    rw [hg]
    exact hq
  · intro x hx y hy hpos
    have hgx := (mem_filter.mp hx).2
    have hgy := (mem_filter.mp hy).2
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext hpos
    · exact hgx.trans hgy.symm
  · intro P hP
    obtain ⟨hb,hd⟩ := mem_filter.mp hP
    let x : AState X A B := ⟨(⟨P,hb⟩,G),hG',hd⟩
    refine ⟨x,?_,rfl⟩
    simp only [mem_filter,mem_univ,true_and]
    rfl

lemma state_card (X : Data) (A B : ℝ) :
    Fintype.card (AState X A B) = ∑ G ∈ lists X, (pts X A B G).card := by
  have hc : (univ : Finset (AState X A B)).card =
      ∑ G ∈ lists X, ((univ : Finset (AState X A B)).filter (fun x => grpA x = G)).card := by
    apply card_eq_sum_card_fiberwise
    intro x _
    exact mem_filter.mpr ⟨mem_univ _, x.property.1⟩
  calc Fintype.card (AState X A B) = (univ : Finset (AState X A B)).card := rfl
    _ = _ := hc.trans (sum_congr rfl fun G hG => fiber_card X A B G hG)

lemma state_card_bound (X : Data) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hinj : ∀ q q' : Site X, Dirty.val q = Dirty.val q' → q = q') :
    (Fintype.card (AState X A B) : ℝ) ≤ 32*A*B * ∑ G ∈ lists X, densG X G := by
  rw [state_card, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun G _ => pts_bound X A B hA hB hinj G

lemma norm_card_bound (X : Data) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hinj : ∀ q q' : Site X, Dirty.val q = Dirty.val q' → q = q') :
    C (setup X)^2 * (Fintype.card (AState X A B) : ℝ) ≤ 32*A*B := by
  calc C (setup X)^2 * (Fintype.card (AState X A B) : ℝ)
      ≤ C (setup X)^2 * (32*A*B * ∑ G ∈ lists X, densG X G) :=
        mul_le_mul_of_nonneg_left (state_card_bound X A B hA hB hinj) (sq_nonneg _)
    _ = (32*A*B) * (C (setup X)^2 * ∑ G ∈ lists X, densG X G) := by ring
    _ ≤ (32*A*B)*1 := mul_le_mul_of_nonneg_left (full_mass X) (by positivity)
    _ = 32*A*B := mul_one _

end PairNorm559
