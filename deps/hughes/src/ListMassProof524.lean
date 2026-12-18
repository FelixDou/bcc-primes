import ListSwap524

set_option backward.isDefEq.respectTransparency false

namespace ListProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem joined_factor (X : Data) (G : Finset (Site X)) :
    ∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G) =
      ∏ i : Fin X.K,
        ∑ T ∈ (S X i).powersetCard (X.J+1),
          if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
          then ∏ q ∈ T \ (G.filter (fun q => q.1=i)), a q else 0 := by
  let f : Fin X.K → Finset (Site X) → ℝ := fun i T =>
    if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
    then ∏ q ∈ T \ (G.filter (fun q => q.1=i)), a q else 0
  have hf (G' : Finset (Site X)) :
      (if JoinedG X G G' then densG X (G' \ G) else 0) =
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
      calc densG X (G' \ G) = ∏ i : Fin X.K,
          ∏ q ∈ (G' \ G).filter (fun q => q.1=i), a q :=
            (prod_fiberwise (G' \ G) (fun q : Site X => q.1) a).symm
        _ = _ := by
          apply prod_congr rfl
          intro i _
          dsimp [f]
          rw [hI, ite_eq_left (hj i), hD]
    · rw [ite_eq_right hj]
      obtain ⟨i,hi⟩ := not_forall.mp hj
      symm
      apply prod_eq_zero (mem_univ i)
      dsimp [f]
      rw [hI, ite_eq_right hi]
  calc (∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G))
      = ∑ G' ∈ lists X, if JoinedG X G G' then densG X (G' \ G) else 0 := sum_filter _ _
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

theorem joined_mass (X : Data) (G : Finset (Site X)) (hG : G ∈ lists X) :
    edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G) ≤ 1 := by
  have hG' : IsG (setup X) G := by
    simpa only [lists, mem_filter, mem_univ, true_and] using hG
  rw [joined_factor]
  unfold edgeC
  rw [← prod_mul_distrib]
  apply prod_le_one₀
  · intro i _
    apply mul_nonneg
    · exact inv_nonneg.mpr (mul_nonneg (V_nonneg X i) (by positivity))
    · apply sum_nonneg
      intro T _
      split_ifs
      · exact prod_nonneg fun q _ => a_nonneg q
      · exact le_refl 0
  · intro i _
    have hle := swap_sum_le (S X i) (G.filter (fun q => q.1=i)) X.J (hG' i) a
      (fun q => a_nonneg q)
    rw [sum_filter] at hle
    have hle' := hle.trans (mul_le_mul_of_nonneg_left (sum_a_le_V X i) (by positivity))
    by_cases hz : Vb X i = 0
    · simp [hz]
    · have hm : Vb X i * ((X.J : ℝ)+1) ≠ 0 := mul_ne_zero hz (by positivity)
      calc (Vb X i * ((X.J : ℝ)+1))⁻¹ *
          (∑ T ∈ (S X i).powersetCard (X.J+1),
            if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
            then ∏ q ∈ T \ (G.filter (fun q => q.1=i)), a q else 0)
          ≤ (Vb X i * ((X.J : ℝ)+1))⁻¹ * (((X.J : ℝ)+1) * Vb X i) :=
            mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr
              (mul_nonneg (V_nonneg X i) (by positivity)))
        _ = 1 := by rw [mul_comm ((X.J : ℝ)+1), inv_mul_cancel₀ hm]

theorem listMass : RootEdge487.ListMass := by
  intro X
  exact ⟨band_normalized X, full_mass X, joined_mass X⟩

end ListProof524
