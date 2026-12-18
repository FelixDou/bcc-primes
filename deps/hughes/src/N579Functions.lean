import N579States
namespace EndV579
open Reg Count Dirty Engine EngineRoot EngineEnd Finset
noncomputable def twoInd (a b : ℤ) (z : ℤ) : ℂ := if z = a ∨ z = b then 1 else 0
lemma twoInd_norm (a b z : ℤ) : ‖twoInd a b z‖ ≤ 1 := by
  unfold twoInd
  split <;> simp
lemma twoInd_support (a b z : ℤ) (hz : twoInd a b z ≠ 0) : z = a ∨ z = b := by
  by_contra he
  exact hz (if_neg he)
lemma twoInd_one_left (a b : ℤ) : twoInd a b a = 1 := if_pos (Or.inl rfl)
lemma twoInd_one_right (a b : ℤ) : twoInd a b b = 1 := if_pos (Or.inr rfl)
lemma fSig_one {X : Data} {A B : ℝ} (s : AState X A B) (m : ℤ)
    (α β : ℤ → ℂ) (hm : (posA s).1 = (prodG X (grpA s) : ℤ)*m)
    (hp : prodG X (grpA s) ≠ 0) (hα : α m = 1) (hβ : β (posA s).2 = 1) :
    fSig X A B (fun _ => 1) α β s = 1 := by
  have hz : (prodG X (grpA s) : ℤ) ≠ 0 := by exact_mod_cast hp
  simp only [fSig, sig, Finset.prod_const_one, map_one, one_mul, hm,
    Int.mul_ediv_cancel_left _ hz, hα, hβ, mul_one]
lemma ListPair.ap_odd {X : Data} (F : ListPair X)
    (hbase : ∀ i, 2 < (F.a i).val) : Odd F.ap := by
  unfold ListPair.ap
  apply Finset.prod_induction
  · exact fun _ _ ha hb => ha.mul hb
  · exact ⟨0, by norm_num⟩
  · intro i _
    exact ((Finset.mem_filter.mp (F.a i).property).2.odd_of_ne_two (by have := hbase i; omega))
lemma ListPair.bp_odd {X : Data} (F : ListPair X)
    (hbase : ∀ i, 2 < (F.b i).val) : Odd F.bp := by
  unfold ListPair.bp
  apply Finset.prod_induction
  · exact fun _ _ ha hb => ha.mul hb
  · exact ⟨0, by norm_num⟩
  · intro i _
    exact ((Finset.mem_filter.mp (F.b i).property).2.odd_of_ne_two (by have := hbase i; omega))
lemma odd_ratio (a b : ℕ) (ha : Odd a) (hab : a ≤ 2*b) : a < 2*b := by
  rcases ha with ⟨k,hk⟩
  omega
end EndV579
