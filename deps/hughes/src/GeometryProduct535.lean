import RootEdgeGeometryEnvelopes487
import RootEdgeScaleFacts487
namespace GeometryProduct535
open Reg Count Dirty Engine EngineRoot RootEdge487 RootDecomp479 Finset
open Classical

lemma band_cap (F : Fixed) (x : ℝ) (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ)
    (hat : At F x X hX k A B) (q : Site X) : (Dirty.val q:ℝ) ≤ Real.exp (F.c * X.w q.1) := by
  have hm := (mem_filter.mp q.2.2).1
  rw [hat.1.1.1 q.1] at hm
  have hn : Dirty.val q ≤ ⌊Real.exp (F.c * X.w q.1)⌋₊ := by
    have hh := mem_range.mp (mem_filter.mp hm).1
    simpa only [Dirty.val] using Nat.le_of_lt_succ hh
  exact (show (Dirty.val q:ℝ) ≤ (⌊Real.exp (F.c * X.w q.1)⌋₊:ℝ) by exact_mod_cast hn).trans
    (Nat.floor_le (Real.exp_pos _).le)

lemma union_card (X : Data) (G G' : Finset (Site X))
    (hG : IsG (setup X) G) (hG' : IsG (setup X) G') (hj : JoinedG X G G') (i : Fin X.K) :
    ((G ∪ G').filter (fun q => q.1=i)).card = X.J+2 := by
  have he : (G ∪ G').filter (fun q => q.1=i) =
      G.filter (fun q => q.1=i) ∪ G'.filter (fun q => q.1=i) := by ext q; simp; tauto
  have hi : G.filter (fun q => q.1=i) ∩ G'.filter (fun q => q.1=i) =
      (G ∩ G').filter (fun q => q.1=i) := by ext q; simp; tauto
  have hh := card_union_add_card_inter (G.filter (fun q => q.1=i)) (G'.filter (fun q => q.1=i))
  rw [← he, hi] at hh
  have hg := hG i
  have hg' := hG' i
  have hji := hj i
  change (G.filter (fun q => q.1=i)).card = X.J+1 at hg
  change (G'.filter (fun q => q.1=i)).card = X.J+1 at hg'
  omega

lemma modulus_cap (F : Fixed) (x : ℝ) (X : Data) (hX : X.K = F.K0) (k : Kern) (A B T : ℝ)
    (hat : At F x X hX k A B) (p : Key X) (hp : p ∈ keys X F.ν T) :
    (RootEdge487.modulus X p:ℝ) ≤ Real.exp (((X.J:ℝ)+2)*H X F.c) := by
  obtain ⟨hp',hj,hl⟩ := mem_filter.mp hp
  have hg := mem_product.mp (mem_product.mp hp').2
  have hG : IsG (setup X) p.2.1 := by simpa only [lists,mem_filter,mem_univ,true_and] using hg.1
  have hG' : IsG (setup X) p.2.2 := by simpa only [lists,mem_filter,mem_univ,true_and] using hg.2
  let U := p.2.1 ∪ p.2.2
  have hprod : ∏ r ∈ U.image Dirty.val, r ≤ ∏ q ∈ U, Dirty.val q := by
    apply prod_image_le_of_one_le
    intro r hr
    obtain ⟨q,_,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp q.2.2).2.one_le
  calc (RootEdge487.modulus X p:ℝ) ≤ ((∏ q ∈ U, Dirty.val q : ℕ):ℝ) := by
        exact_mod_cast hprod
    _ = ∏ i : Fin X.K, ∏ q ∈ U.filter (fun q => q.1=i), (Dirty.val q:ℝ) := by
      push_cast
      exact (prod_fiberwise U (fun q : Site X => q.1) (fun q => (Dirty.val q:ℝ))).symm
    _ ≤ ∏ i : Fin X.K, Real.exp (F.c * X.w i) ^ (X.J+2) := by
      apply prod_le_prod₀
      · intro i _; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      · intro i _
        calc (∏ q ∈ U.filter (fun q => q.1=i), (Dirty.val q:ℝ)) ≤
            ∏ q ∈ U.filter (fun q => q.1=i), Real.exp (F.c * X.w i) := by
              apply prod_le_prod₀
              · intro q _; exact Nat.cast_nonneg _
              · intro q hq
                have hi := (mem_filter.mp hq).2
                simpa only [hi] using band_cap F x X hX k A B hat q
          _ = _ := by rw [prod_const,union_card X p.2.1 p.2.2 hG hG' hj i]
    _ = Real.exp (((X.J:ℝ)+2)*H X F.c) := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      simp only [Nat.cast_add, Nat.cast_ofNat]
      rw [H,mul_sum]

end GeometryProduct535
