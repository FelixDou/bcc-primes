import RootEdgeBadBoundary487

set_option backward.isDefEq.respectTransparency false

namespace BoundaryProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem real_natAbs (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
  have h := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
  simpa only [Int.cast_natCast,Int.cast_abs] using h

theorem distance_lipschitz : LipschitzWith 1 dZ := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h (u v : ℝ) : dZ u ≤ |u-v| + dZ v := by
    calc dZ u ≤ |u - (round v : ℤ)| := round_le u (round v)
      _ = |(u-v) + (v-(round v : ℤ))| := by congr 1; ring
      _ ≤ |u-v| + dZ v := abs_add_le _ _
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have hxy := h x y
  have hyx := h y x
  rw [abs_sub_comm y x] at hyx
  constructor <;> linarith

noncomputable def signedCuts (n : ℤ) (δ σ : ℝ) : Finset ℝ :=
  let L : ℤ := ⌊min 0 (n:ℝ) - σ*δ⌋
  (Finset.Icc L (L + n.natAbs)).image (fun j : ℤ => ((j:ℝ)+σ*δ)/(n:ℝ))

noncomputable def scalarCuts (n : ℤ) (δ : ℝ) : Finset ℝ :=
  if n = 0 then ∅ else signedCuts n δ 1 ∪ signedCuts n δ (-1)

theorem signed_card (n : ℤ) (δ σ : ℝ) :
    (signedCuts n δ σ).card ≤ n.natAbs + 1 := by
  unfold signedCuts
  apply (card_image_le).trans
  rw [Int.card_Icc]
  omega

theorem scalar_card (n : ℤ) (δ : ℝ) :
    ((scalarCuts n δ).card : ℝ) ≤ 2 * (|(n:ℝ)| + 1) := by
  unfold scalarCuts
  split_ifs
  · simp only [card_empty,Nat.cast_zero]
    positivity
  · have hc := (card_union_le (signedCuts n δ 1) (signedCuts n δ (-1))).trans
      (Nat.add_le_add (signed_card n δ 1) (signed_card n δ (-1)))
    have hc' : ((signedCuts n δ 1 ∪ signedCuts n δ (-1)).card : ℝ) ≤
        (n.natAbs:ℝ)+1+((n.natAbs:ℝ)+1) := by exact_mod_cast hc
    calc ((signedCuts n δ 1 ∪ signedCuts n δ (-1)).card:ℝ)
        ≤ (n.natAbs:ℝ)+1+((n.natAbs:ℝ)+1) := hc'
      _ = 2*(|(n:ℝ)|+1) := by rw [real_natAbs]; ring

theorem signed_cover (n : ℤ) (hn : n ≠ 0) (δ σ r : ℝ) (hr : r ∈ Set.Ico 0 1)
    (j : ℤ) (hj : (n:ℝ)*r-σ*δ=j) : r ∈ signedCuts n δ σ := by
  let l : ℝ := min 0 (n:ℝ)-σ*δ
  have hnr : min 0 (n:ℝ) ≤ (n:ℝ)*r ∧
      (n:ℝ)*r ≤ min 0 (n:ℝ)+|(n:ℝ)| := by
    by_cases h : 0 ≤ (n:ℝ)
    · rw [min_eq_left h, abs_of_nonneg h]
      exact ⟨mul_nonneg h hr.1, by nlinarith [hr.2]⟩
    · have h' := le_of_not_ge h
      rw [min_eq_right h', abs_of_nonpos h']
      exact ⟨by nlinarith [hr.2], by nlinarith [mul_nonpos_of_nonpos_of_nonneg h' hr.1]⟩
  have hlow : (⌊l⌋ : ℤ) ≤ j := by
    apply Int.cast_le.mp (show (⌊l⌋ : ℝ) ≤ (j:ℝ) from
      (Int.floor_le l).trans (by dsimp [l]; linarith [hnr.1]))
  have hupp : j ≤ ⌊l⌋ + n.natAbs := by
    have hx := Int.lt_floor_add_one l
    have hh : (j:ℝ) < (⌊l⌋:ℝ) + (n.natAbs:ℝ)+1 := by
      rw [real_natAbs]
      dsimp [l] at hx
      linarith [hnr.2]
    have hhI : (j:ℝ) < ((⌊l⌋+(n.natAbs:ℤ)+1:ℤ):ℝ) := by
      push_cast
      simpa only [real_natAbs] using hh
    have : j < ⌊l⌋+(n.natAbs:ℤ)+1 := Int.cast_lt.mp hhI
    omega
  unfold signedCuts
  apply mem_image.mpr
  refine ⟨j,mem_Icc.mpr ⟨hlow,hupp⟩,?_⟩
  apply (div_eq_iff (Int.cast_ne_zero.mpr hn)).mpr
  linarith

theorem equality_covered (n : ℤ) (hn : n ≠ 0) (δ r : ℝ) (hr : r ∈ Set.Ico 0 1)
    (he : dZ ((n:ℝ)*r) = δ) : r ∈ scalarCuts n δ := by
  have hδ : 0 ≤ δ := he ▸ abs_nonneg _
  have he' := (abs_eq hδ).mp he
  rw [scalarCuts, ite_eq_right hn, mem_union]
  rcases he' with he' | he'
  · left
    apply signed_cover n hn δ 1 r hr (round ((n:ℝ)*r))
    linarith
  · right
    apply signed_cover n hn δ (-1) r hr (round ((n:ℝ)*r))
    linarith

def Avoid (cuts : Finset ℝ) (r r' : ℝ) : Prop :=
  ∀ b ∈ cuts, b < min r r' ∨ max r r' < b

theorem scalar_const (n : ℤ) (δ r r' : ℝ) (hr : r ∈ Set.Ico 0 1)
    (hr' : r' ∈ Set.Ico 0 1) (hav : Avoid (scalarCuts n δ) r r') :
    (δ < dZ ((n:ℝ)*r) ↔ δ < dZ ((n:ℝ)*r')) ∧
    (δ ≤ dZ ((n:ℝ)*r) ↔ δ ≤ dZ ((n:ℝ)*r')) := by
  by_cases hn : n = 0
  · simp [hn]
  have hordered (a b : ℝ) (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1)
      (hab : a ≤ b) (hv : Avoid (scalarCuts n δ) a b) :
      (δ < dZ ((n:ℝ)*a) ↔ δ < dZ ((n:ℝ)*b)) ∧
      (δ ≤ dZ ((n:ℝ)*a) ↔ δ ≤ dZ ((n:ℝ)*b)) := by
    have hno (t : ℝ) (ht : t ∈ Set.Icc a b) : dZ ((n:ℝ)*t) ≠ δ := by
      intro he
      have hmem := equality_covered n hn δ t ⟨ha.1.trans ht.1,ht.2.trans_lt hb.2⟩ he
      have havoid := hv t hmem
      rw [min_eq_left hab,max_eq_right hab] at havoid
      rcases havoid with h | h <;> linarith [ht.1,ht.2]
    have hc : ContinuousOn (fun t : ℝ => dZ ((n:ℝ)*t)) (Set.Icc a b) :=
      (distance_lipschitz.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,⟨fun h => ?_,fun h => ?_⟩⟩
    · by_contra hf
      have hf' := le_of_not_gt hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc ⟨hf',h.le⟩
      exact hno t ht he
    · by_contra hf
      have hf' := le_of_not_gt hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc ⟨hf',h.le⟩
      exact hno t ht he
    · by_contra hf
      have hf' := lt_of_not_ge hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc ⟨hf'.le,h⟩
      exact hno t ht he
    · by_contra hf
      have hf' := lt_of_not_ge hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc ⟨hf'.le,h⟩
      exact hno t ht he
  rcases le_total r r' with h | h
  · exact hordered r r' hr hr' h hav
  · have hav' : Avoid (scalarCuts n δ) r' r := by
      simpa only [Avoid,min_comm,max_comm] using hav
    have hh := hordered r' r hr' hr h hav'
    exact ⟨hh.1.symm,hh.2.symm⟩

noncomputable def allCuts {α : Type*} (I : Finset α) (freq : α → ℤ) (threshold : α → ℝ) : Finset ℝ :=
  I.biUnion (fun a => scalarCuts (freq a) (threshold a))

theorem all_card {α : Type*} (I : Finset α) (freq : α → ℤ) (threshold : α → ℝ)
    (M N : ℝ) (hM : (I.card:ℝ) ≤ M) (hN : ∀ a ∈ I, |(freq a:ℝ)| ≤ N)
    (hN0 : 0 ≤ N) :
    ((allCuts I freq threshold).card:ℝ) ≤ 2*M*(N+1) := by
  have hu : ((allCuts I freq threshold).card:ℝ) ≤
      ∑ a ∈ I, ((scalarCuts (freq a) (threshold a)).card:ℝ) := by
    exact_mod_cast (card_biUnion_le : (allCuts I freq threshold).card ≤ _)
  calc ((allCuts I freq threshold).card:ℝ)
      ≤ ∑ a ∈ I, 2*(|(freq a:ℝ)|+1) :=
        hu.trans (sum_le_sum fun a _ => scalar_card (freq a) (threshold a))
    _ ≤ ∑ a ∈ I, 2*(N+1) := by gcongr with a ha; exact hN a ha
    _ = (I.card:ℝ)*(2*(N+1)) := by simp
    _ ≤ M*(2*(N+1)) := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = _ := by ring

theorem all_avoid {α : Type*} (I : Finset α) (freq : α → ℤ) (threshold : α → ℝ)
    (r r' : ℝ) (h : Avoid (allCuts I freq threshold) r r') (a : α) (ha : a ∈ I) :
    Avoid (scalarCuts (freq a) (threshold a)) r r' := by
  intro b hb
  exact h b (mem_biUnion.mpr ⟨a,ha,hb⟩)

end BoundaryProof524
