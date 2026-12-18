import MassSwap535
set_option backward.isDefEq.respectTransparency false
namespace MassCounts535
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical
theorem joined_factor (X : Data) (G : Finset (Site X)) :
    ∑ G' ∈ (lists X).filter (JoinedG X G), (1:ℝ) =
      ∏ i : Fin X.K,
        ∑ T ∈ (S X i).powersetCard (X.J+1),
          if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
          then (1:ℝ) else 0 := by
  let f : Fin X.K → Finset (Site X) → ℝ := fun i T =>
    if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
    then (1:ℝ) else 0
  have hf (G' : Finset (Site X)) :
      (if JoinedG X G G' then (1:ℝ) else 0) =
        ∏ i : Fin X.K, f i (G'.filter (fun q => q.1=i)) := by
    have hI (i : Fin X.K) :
        G.filter (fun q => q.1=i) ∩ G'.filter (fun q => q.1=i) =
        (G ∩ G').filter (fun q => q.1=i) := by
      ext q
      simp only [mem_filter, mem_inter]
      tauto
    have hD (i : Fin X.K) :
        G'.filter (fun q => q.1=i) \ G.filter (fun q => q.1=i) =
        (G' \ G).filter (fun q => q.1=i) := by
      ext q
      simp only [mem_filter, mem_sdiff]
      tauto
    by_cases hj : JoinedG X G G'
    · rw [ite_eq_left hj]
      calc (1:ℝ) = ∏ i : Fin X.K, (1:ℝ) := by simp
        _ = _ := by
          apply prod_congr rfl
          intro i _
          dsimp [f]
          rw [hI, ite_eq_left (hj i)]
    · rw [ite_eq_right hj]
      obtain ⟨i,hi⟩ := not_forall.mp hj
      symm
      apply prod_eq_zero (mem_univ i)
      dsimp [f]
      rw [hI, ite_eq_right hi]
  calc (∑ G' ∈ (lists X).filter (JoinedG X G), (1:ℝ))
      = ∑ G' ∈ lists X, if JoinedG X G G' then (1:ℝ) else 0 := sum_filter _ _
    _ = ∑ G' ∈ lists X, ∏ i : Fin X.K, f i (G'.filter (fun q => q.1=i)) :=
      sum_congr rfl (fun G' _ => hf G')
    _ = _ := by
      have hh := Reg.Norm249.sum_isG_prod (setup X) f
      unfold IsG at hh
      dsimp only [Dirty.setup] at hh
      have hlists : lists X = univ.filter (fun H : Finset (Site X) =>
          ∀ i : Fin X.K, (H.filter (fun q => q.1=i)).card = X.J+1) := by
        ext H
        unfold lists IsG
        dsimp only [Dirty.setup]
        simp only [mem_filter, mem_univ, true_and]
      rw [hlists, hh]
      rfl


theorem joined_count (X : Data) (c : ℝ)
    (hr : ∀ i : Fin X.K, ((P X i).card : ℝ) / Vb X i ≤ Real.exp (c * X.w i))
    (G : Finset (Site X)) (hG : G ∈ lists X) :
    edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), (1:ℝ) ≤ Real.exp (H X c) := by
  have hG' : IsG (setup X) G := by
    simpa only [lists, mem_filter, mem_univ, true_and] using hG
  rw [joined_factor]
  unfold edgeC
  rw [← prod_mul_distrib]
  calc (∏ i : Fin X.K, (Vb X i * ((X.J:ℝ)+1))⁻¹ *
      ∑ T ∈ (S X i).powersetCard (X.J+1),
        if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J then (1:ℝ) else 0)
      ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) := by
        apply prod_le_prod₀
        · intro i _
          apply mul_nonneg (inv_nonneg.mpr (mul_nonneg (V_nonneg X i) (by positivity)))
          exact sum_nonneg (fun T _ => by split_ifs <;> norm_num)
        · intro i _
          have hle := swap_sum_le (S X i) (G.filter (fun q => q.1=i)) X.J (hG' i)
            (fun _ => (1:ℝ)) (fun _ => by norm_num)
          simp only [prod_const_one] at hle
          rw [sum_filter] at hle
          have he : (∑ q ∈ S X i, (1:ℝ)) = ((P X i).card : ℝ) := by
            simpa using band_sum X i (fun _ => (1:ℝ))
          rw [he] at hle
          calc (Vb X i * ((X.J:ℝ)+1))⁻¹ *
              (∑ T ∈ (S X i).powersetCard (X.J+1),
                if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J then (1:ℝ) else 0)
              ≤ (Vb X i * ((X.J:ℝ)+1))⁻¹ * (((X.J:ℝ)+1) * ((P X i).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (mul_nonneg (V_nonneg X i) (by positivity)))
            _ = ((P X i).card : ℝ) / Vb X i := by
              simp only [mul_inv_rev, div_eq_mul_inv]
              have hm : (X.J:ℝ)+1 ≠ 0 := by positivity
              field_simp
            _ ≤ Real.exp (c * X.w i) := hr i
    _ = Real.exp (H X c) := (Real.exp_sum _ _).symm

end MassCounts535
