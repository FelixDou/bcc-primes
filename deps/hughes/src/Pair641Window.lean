import Pair641Basic

namespace PairBound641
open Classical

lemma nat_card_le_diameter (s : Finset ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, (y:ℝ)-(x:ℝ) ≤ d) : (s.card:ℝ) ≤ d+1 := by
  by_cases hs : s.Nonempty
  · let p := s.min' hs
    let q := s.max' hs
    have hp : p ∈ s := Finset.min'_mem s hs
    have hq : q ∈ s := Finset.max'_mem s hs
    have hpq : p ≤ q := Finset.min'_le s q hq
    have hsub : s ⊆ Finset.Icc p q := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le s x hx, Finset.le_max' s x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hnat : s.card + p ≤ q + 1 := by omega
    have hr : (s.card:ℝ)+(p:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hnat
    have hd' := hdiam p hp q hq
    linarith
  · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [this]
    linarith

lemma strip_degree (D c d u : ℕ) (Y W : ℝ)
    (hY : 0 < Y) (hd : Y ≤ (d:ℝ)) (hW : 0 ≤ W) :
    (((Finset.Icc 1 D).filter
      (fun v : ℕ => |(c:ℝ)*(u:ℝ)-(d:ℝ)*(v:ℝ)| ≤ W)).card:ℝ) ≤ 2*W/Y+1 := by
  apply nat_card_le_diameter _ _ (by positivity)
  intro v hv w hw
  have hv' := abs_le.mp (Finset.mem_filter.mp hv).2
  have hw' := abs_le.mp (Finset.mem_filter.mp hw).2
  apply (le_div_iff₀ hY).mpr
  by_cases h : (v:ℝ) ≤ w
  · have hm := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h)
    nlinarith
  · have : (w:ℝ)-(v:ℝ) ≤ 0 := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg this hY.le]

lemma window_degrees (D a b : ℕ) (Y T0 nν : ℝ)
    (hY : 0 < Y) (hT0 : 0 ≤ T0) (hn : 0 ≤ nν)
    (ha : Y ≤ (a:ℝ)) (hb : Y ≤ (b:ℝ)) :
    (∀ u ∈ Finset.Icc 1 D,
      (((Finset.Icc 1 D).filter
        (fun v : ℕ => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)).card:ℝ) ≤ 2*T0*nν+1) ∧
    (∀ v ∈ Finset.Icc 1 D,
      (((Finset.Icc 1 D).filter
        (fun u : ℕ => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)).card:ℝ) ≤ 2*T0*nν+1) := by
  have he : 2*(T0*nν*Y)/Y+1 = 2*T0*nν+1 := by field_simp
  constructor
  · intro u _
    simpa only [he] using strip_degree D b a u Y (T0*nν*Y) hY ha (by positivity)
  · intro v _
    have h := strip_degree D a b v Y (T0*nν*Y) hY hb (by positivity)
    simpa only [abs_sub_comm, he] using h

lemma edge_square_bound (I : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (C0 : ℝ) (f : ℕ → ℝ)
    (hrow : ∀ u ∈ I, ((I.filter (rel u)).card:ℝ) ≤ C0)
    (hcol : ∀ v ∈ I, ((I.filter (fun u => rel u v)).card:ℝ) ≤ C0) :
    (∑ uv ∈ (I.product I).filter (fun uv => rel uv.1 uv.2), f uv.1*f uv.2) ≤
      C0 * ∑ j ∈ I, (f j)^2 := by
  let E := (I.product I).filter (fun uv => rel uv.1 uv.2)
  have hleft : (∑ uv ∈ E, (f uv.1)^2) ≤ C0 * ∑ j ∈ I, (f j)^2 := by
    calc
      _ = ∑ u ∈ I, ((I.filter (rel u)).card:ℝ)*(f u)^2 := by
        simp only [E, Finset.sum_filter, Finset.product_eq_sprod]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ u ∈ I, C0*(f u)^2 := Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_right (hrow u hu) (sq_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have hright : (∑ uv ∈ E, (f uv.2)^2) ≤ C0 * ∑ j ∈ I, (f j)^2 := by
    calc
      _ = ∑ v ∈ I, ((I.filter (fun u => rel u v)).card:ℝ)*(f v)^2 := by
        simp only [E, Finset.sum_filter, Finset.product_eq_sprod]
        rw [Finset.sum_product, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ v ∈ I, C0*(f v)^2 := Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_right (hcol v hv) (sq_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have hpt : (∑ uv ∈ E, 2*(f uv.1*f uv.2)) ≤
      ∑ uv ∈ E, ((f uv.1)^2 + (f uv.2)^2) := by
    apply Finset.sum_le_sum
    intro uv _
    nlinarith [sq_nonneg (f uv.1-f uv.2)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hpt
  change (∑ uv ∈ E, _) ≤ _
  linarith

lemma box_relation_le (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (rel : ℕ → ℕ → Prop) :
    (((Bbox M N).filter (fun q => rel (prod1 q) (prod2 q))).card:ℝ) ≤
      ∑ uv ∈ ((Finset.Icc 1 ⌊4*(M*N)⌋₊).product (Finset.Icc 1 ⌊4*(M*N)⌋₊)).filter
        (fun uv => rel uv.1 uv.2), tau uv.1 * tau uv.2 := by
  let I := Finset.Icc 1 ⌊4*(M*N)⌋₊
  let E := (I.product I).filter (fun uv => rel uv.1 uv.2)
  have hsub : (Bbox M N).filter (fun q => rel (prod1 q) (prod2 q)) ⊆
      E.biUnion (fun uv => (CF M N uv.1).product (CF M N uv.2)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq,hr⟩
    rcases Finset.mem_product.mp hq with ⟨h1,h2⟩
    have hp1 := pair_products M N hM hN q.1 h1
    have hp2 := pair_products M N hM hN q.2 h2
    refine Finset.mem_biUnion.mpr ⟨(prod1 q,prod2 q), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp1.1,hp1.2.1⟩, Finset.mem_Icc.mpr ⟨hp2.1,hp2.2.1⟩⟩, hr⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1,rfl⟩,
        Finset.mem_filter.mpr ⟨h2,rfl⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hr : (((Bbox M N).filter (fun q => rel (prod1 q) (prod2 q))).card:ℝ) ≤
      ∑ uv ∈ E, ((CF M N uv.1).card:ℝ)*((CF M N uv.2).card:ℝ) := by
    simp only [Finset.product_eq_sprod, Finset.card_product] at hc
    exact_mod_cast hc
  apply hr.trans
  apply Finset.sum_le_sum
  intro uv _
  exact mul_le_mul (CF_le_tau M N _) (CF_le_tau M N _) (Nat.cast_nonneg _) (by unfold tau; positivity)

lemma window_count_bound (M N Y T0 nν : ℝ) (a b : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y)
    (hT0 : 0 ≤ T0) (hn : 0 ≤ nν)
    (ha : Y ≤ (a:ℝ)) (hb : Y ≤ (b:ℝ)) :
    (((Bbox M N).filter (fun q => |(detval a b q:ℝ)| ≤ T0*nν*Y)).card:ℝ) ≤
      (2*T0*nν+1) * ∑ j ∈ Finset.Icc 1 ⌊4*(M*N)⌋₊, (tau j)^2 := by
  have h1 := box_relation_le M N hM hN
    (fun u v => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)
  have hd := window_degrees ⌊4*(M*N)⌋₊ a b Y T0 nν hY hT0 hn ha hb
  have h2 := edge_square_bound (Finset.Icc 1 ⌊4*(M*N)⌋₊)
    (fun u v => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y) (2*T0*nν+1) tau hd.1 hd.2
  simpa only [detval, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h1.trans h2

end PairBound641
