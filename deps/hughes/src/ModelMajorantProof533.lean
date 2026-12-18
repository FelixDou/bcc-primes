import RootZ
import RootEdgeKernelSums487
import RootEdgeListMass487
import RootEdgeModelMajorant487

namespace ModelMajorantProof533
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

lemma dens_nonneg (X : Data) (G : Finset (Site X)) : 0 ≤ densG X G := by
  unfold densG
  exact Finset.prod_nonneg (fun q _ => inv_nonneg.mpr (by positivity))

lemma edge_nonneg (X : Data) : 0 ≤ edgeC X := by
  unfold edgeC
  apply Finset.prod_nonneg
  intro i _
  apply inv_nonneg.mpr
  apply mul_nonneg
  · exact Finset.sum_nonneg (fun p _ => by positivity)
  · positivity

lemma dprod_pos (X : Data) (G G' : Finset (Site X)) : 1 ≤ DprodG X G G' := by
  unfold DprodG
  apply Finset.one_le_prod
  intro q _
  exact (Finset.mem_filter.mp q.2.2).2.one_le

lemma dens_union (X : Data) (G G' : Finset (Site X)) :
    densG X (G ∪ G') = densG X G * densG X (G' \ G) := by
  classical
  unfold densG
  have hd : Disjoint G (G' \ G) := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact (Finset.mem_sdiff.mp hq').2 hq
  rw [← Finset.prod_union hd]
  congr 1
  ext q
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

lemma weight_eq (X : Data) (k : Kern) (comp rev : Bool) (p : Key X) :
    weight X k comp rev p = edgeC X *
      ‖modelK k comp rev e1 p.1 (DprodG X p.2.1 p.2.2)
        (aprodG X p.2.1 p.2.2) (bprodG X p.2.1 p.2.2)‖ := by
  rw [weight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (edge_nonneg X)]

lemma model_nonneg (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ)
    (comp rev : Bool) (q : ℝ × ℝ × ℝ) :
    0 ≤ model X k ν A B T comp rev q := by
  classical
  unfold model
  apply mul_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro p _
  apply mul_nonneg (mul_nonneg (norm_nonneg _) (dens_nonneg X _))
  split_ifs <;> norm_num

lemma row_bound (hz : EngineRoot.Z) (hk : KernelSums)
    (F : Fixed) (hF : Valid F) (x : ℝ) (X : Data) (hX : X.K = F.K0)
    (k : Kern) (A B T : ℝ) (hat : At F x X hX k A B)
    (hL : 1 ≤ Real.log x) (hA : 0 < A) (hB : 0 < B) (hT : 1 ≤ T)
    (comp rev : Bool) (q : ℝ × ℝ × ℝ) (hq : q ∈ rootBox)
    (G G' : Finset (Site X)) :
    (∑ z ∈ Zset F.ν A B T q.1 q.2.1 q.2.2,
      ‖modelK k comp rev e1 z (DprodG X G G') (aprodG X G G') (bprodG X G G')‖) ≤
      sumConstant F * Real.log x ^ (3 * F.A0) := by
  rcases hq with ⟨⟨hs1,hs16⟩,⟨ht1,ht2⟩,hr0,hr1⟩
  obtain ⟨he, hp, hr, _⟩ := hz.1 F.ν A B T q.1 q.2.1 q.2.2
    hF.1 hA hB hT hs1 hs16 ht1 ht2 hr0 hr1
  let Zr : PositionSet ((F.ν : ℝ) * q.2.2) :=
    ⟨Zset F.ν A B T q.1 q.2.1 q.2.2, hp, he, hr⟩
  have hA0 : 0 < F.A0 := lt_of_lt_of_le zero_lt_one hF.2.2.2.2.2.1
  have hψ : ∀ t, |k.ψ1 t| ≤ F.ψm := by
    rw [hat.1.2.2.2.2.2.2]
    exact hF.2.2.2.2.2.2.2.2.2.1
  have hsupport : ∀ t, F.T0 < |t| → k.ψ1 t = 0 := by
    rw [hat.1.2.2.2.2.2.2]
    exact hF.2.2.2.2.2.2.2.2.2.2
  have hb := hk k (Real.log x) F.A0 F.ηm F.ψm F.T0 _ Zr
    (DprodG X G G') (aprodG X G G') (bprodG X G G') hL hA0
    hat.1.1.2.2.2.2.1 (dprod_pos X G G') hat.1.2.2.2.2.1 hψ hsupport
    hat.1.2.2.2.1 rev
  have hpow : 1 ≤ Real.log x ^ (3 * F.A0) :=
    Real.one_le_rpow hL (by positivity)
  have hm : 0 ≤ F.ηm ^ 2 * max F.ψm 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have hc : 16 * F.ηm ^ 2 * max F.ψm 0 ≤ sumConstant F := by
    unfold sumConstant U
    nlinarith [le_max_right F.T0 0]
  cases comp with
  | false =>
    exact hb.1.trans (hc.trans (le_mul_of_one_le_right (by unfold sumConstant U; positivity) hpow))
  | true => exact hb.2

end ModelMajorantProof533

namespace ModelMajorantProof533
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

open Classical in
lemma model_le_rows (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ)
    (comp rev : Bool) (q : ℝ × ℝ × ℝ) :
    model X k ν A B T comp rev q ≤
      C (setup X) ^ 2 * ∑ G ∈ lists X, ∑ G' ∈ (lists X).filter (JoinedG X G),
        (edgeC X * densG X G * densG X (G' \ G) *
          (if badRoot X k ν G q.2.2 then (1 : ℝ) else 0)) *
        ∑ z ∈ Zset ν A B T q.1 q.2.1 q.2.2,
          ‖modelK k comp rev e1 z (DprodG X G G') (aprodG X G G') (bprodG X G G')‖ := by
  classical
  let Zs := Zset ν A B T q.1 q.2.1 q.2.2
  let H := (keys X ν T).filter (fun p => q ∈ region X k ν A B p)
  let S := Zs ×ˢ ((lists X ×ˢ lists X).filter (fun g => JoinedG X g.1 g.2))
  let f : Key X → ℝ := fun p =>
    (edgeC X * densG X p.2.1 * densG X (p.2.2 \ p.2.1) *
      (if badRoot X k ν p.2.1 q.2.2 then (1 : ℝ) else 0)) *
    ‖modelK k comp rev e1 p.1 (DprodG X p.2.1 p.2.2)
      (aprodG X p.2.1 p.2.2) (bprodG X p.2.1 p.2.2)‖
  have hf : ∀ p, 0 ≤ f p := by
    intro p
    dsimp [f]
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (by split_ifs <;> norm_num)
    exact mul_nonneg (mul_nonneg (edge_nonneg X) (dens_nonneg X _)) (dens_nonneg X _)
  have hHS : H ⊆ S := by
    intro p hp
    obtain ⟨hk, hreg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprod, hj, hlines⟩ := Finset.mem_filter.mp hk
    obtain ⟨hz, hlists⟩ := Finset.mem_product.mp hprod
    obtain ⟨hbox, hc⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨hlists, hj⟩⟩
    exact Finset.mem_filter.mpr ⟨hbox, hc, hreg.2.1⟩
  have hmodel : model X k ν A B T comp rev q = C (setup X) ^ 2 * ∑ p ∈ H, f p := by
    unfold model
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hreg : q ∈ region X k ν A B p
    · simp only [hreg, ite_true, mul_one]
      rw [weight_eq, density, dens_union]
      dsimp [f]
      rw [ite_eq_left hreg.2.2]
      ring
    · simp only [hreg, ite_false, mul_zero]
  have hrows : (∑ p ∈ S, f p) =
      ∑ G ∈ lists X, ∑ G' ∈ (lists X).filter (JoinedG X G),
        (edgeC X * densG X G * densG X (G' \ G) *
          (if badRoot X k ν G q.2.2 then (1 : ℝ) else 0)) *
        ∑ z ∈ Zs, ‖modelK k comp rev e1 z
          (DprodG X G G') (aprodG X G G') (bprodG X G G')‖ := by
    dsimp [S]
    rw [Finset.sum_product, Finset.sum_comm]
    simp only [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro G hG
    apply Finset.sum_congr rfl
    intro G' hG'
    by_cases hj : JoinedG X G G'
    · simp only [hj, ite_true]
      dsimp [f]
      rw [Finset.mul_sum]
    · simp only [hj, ite_false]
  rw [hmodel, ← hrows]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg hHS (fun p _ _ => hf p)

lemma majorant (hz : EngineRoot.Z) (hk : KernelSums) (hm : ListMass) : ModelMajorant := by
  classical
  intro F hF x X hX k A B T hat hL hA hB hT comp rev q hq
  refine ⟨model_nonneg X k F.ν A B T comp rev q, ?_⟩
  let S := sumConstant F * Real.log x ^ (3 * F.A0)
  let beta : Finset (Site X) → ℝ := fun G => if badRoot X k F.ν G q.2.2 then 1 else 0
  have hb : ∀ G, 0 ≤ beta G := by intro G; dsimp [beta]; split_ifs <;> norm_num
  have hs : 0 ≤ S := by dsimp [S, sumConstant, U]; positivity
  have hrow := row_bound hz hk F hF x X hX k A B T hat hL hA hB hT comp rev q hq
  have hstep : model X k F.ν A B T comp rev q ≤
      C (setup X) ^ 2 * ∑ G ∈ lists X, ∑ G' ∈ (lists X).filter (JoinedG X G),
        (edgeC X * densG X G * densG X (G' \ G) * beta G) * S := by
    apply (model_le_rows X k F.ν A B T comp rev q).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Finset.sum_le_sum
    intro G hG
    apply Finset.sum_le_sum
    intro G' hG'
    exact mul_le_mul_of_nonneg_left (hrow G G')
      (mul_nonneg (mul_nonneg (mul_nonneg (edge_nonneg X) (dens_nonneg X _))
        (dens_nonneg X _)) (hb G))
  have hmass : ∀ G ∈ lists X,
      (∑ G' ∈ (lists X).filter (JoinedG X G),
        (edgeC X * densG X G * densG X (G' \ G) * beta G) * S) ≤
      S * (densG X G * beta G) := by
    intro G hG
    calc
      _ = S * (densG X G * beta G) *
          (edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro G' hG'
        ring
      _ ≤ S * (densG X G * beta G) * 1 :=
        mul_le_mul_of_nonneg_left ((hm X).2.2 G hG)
          (mul_nonneg hs (mul_nonneg (dens_nonneg X G) (hb G)))
      _ = _ := mul_one _
  calc
    _ ≤ C (setup X) ^ 2 * ∑ G ∈ lists X, S * (densG X G * beta G) :=
      hstep.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmass) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]; ring

end ModelMajorantProof533
