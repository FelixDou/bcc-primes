import MassCounts535

set_option backward.isDefEq.respectTransparency false

namespace MassCounts535
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem swap_spec {α : Type*} [DecidableEq α] (S A B : Finset α) (n : ℕ)
    (hA : A.card = n+1) (hB : B.card = n+1) (hI : (A ∩ B).card = n)
    (hBS : B ⊆ S) :
    ∃ p ∈ A ×ˢ S, A \ B = {p.1} ∧ B \ A = {p.2} := by
  have h1 : (A \ B).card = 1 := by
    have h := card_sdiff_add_card_inter A B
    omega
  have h2 : (B \ A).card = 1 := by
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h
    omega
  obtain ⟨b,hb⟩ := card_eq_one.mp h1
  obtain ⟨a,ha⟩ := card_eq_one.mp h2
  have hb' : b ∈ A \ B := by rw [hb]; simp
  have ha' : a ∈ B \ A := by rw [ha]; simp
  exact ⟨(b,a), mem_product.mpr ⟨(mem_sdiff.mp hb').1,hBS (mem_sdiff.mp ha').1⟩,hb,ha⟩

theorem swap_sum_le {α : Type*} [DecidableEq α] (S A : Finset α) (n : ℕ)
    (hA : A.card = n+1) (w : α → ℝ) (hw : ∀ q, 0 ≤ w q) :
    ∑ B ∈ (S.powersetCard (n+1)).filter (fun B => (A ∩ B).card = n),
      ∏ q ∈ B \ A, w q ≤ ((n:ℝ)+1) * ∑ q ∈ S, w q := by
  let T := (S.powersetCard (n+1)).filter (fun B => (A ∩ B).card = n)
  have hex (B : {B // B ∈ T}) :
      ∃ p ∈ A ×ˢ S, A \ B.val = {p.1} ∧ B.val \ A = {p.2} := by
    have h := mem_filter.mp B.property
    exact swap_spec S A B.val n hA (mem_powersetCard.mp h.1).2 h.2 (mem_powersetCard.mp h.1).1
  let e : {B // B ∈ T} → α × α := fun B => Classical.choose (hex B)
  have he (B : {B // B ∈ T}) :
      e B ∈ A ×ˢ S ∧ A \ B.val = {(e B).1} ∧ B.val \ A = {(e B).2} :=
    Classical.choose_spec (hex B)
  have hinj : Function.Injective e := by
    intro B C h
    apply Subtype.ext
    have h1 : A \ B.val = A \ C.val := by rw [(he B).2.1,(he C).2.1,h]
    have h2 : B.val \ A = C.val \ A := by rw [(he B).2.2,(he C).2.2,h]
    ext q
    have h1' := Finset.ext_iff.mp h1 q
    have h2' := Finset.ext_iff.mp h2 q
    simp only [mem_sdiff] at h1' h2'
    tauto
  calc (∑ B ∈ T, ∏ q ∈ B \ A, w q)
      = ∑ B : {B // B ∈ T}, ∏ q ∈ B.val \ A, w q := by
        exact sum_subtype T (by intro B; rfl) (fun B : Finset α => ∏ q ∈ B \ A, w q)
    _ ≤ ∑ p ∈ A ×ˢ S, w p.2 := by
      apply sum_le_sum_of_injOn e (fun _ _ _ _ h => hinj h)
      · intro p hp
        obtain ⟨B,_,rfl⟩ := mem_image.mp hp
        exact (he B).1
      · intro B _
        rw [(he B).2.2]
        simp
      · intro p _ _
        exact hw p.2
    _ = ((n:ℝ)+1) * ∑ q ∈ S, w q := by
      rw [sum_product]
      simp [hA, Nat.cast_add, Nat.cast_one]

end MassCounts535
