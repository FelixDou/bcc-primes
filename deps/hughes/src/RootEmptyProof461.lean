import RootEdges461

namespace EngineRoot
open Reg Count Dirty Engine Matrix MeasureTheory

namespace EdgeProof461

/-- Adapted from closed Dirty R271Gen.card_sdiff_band. -/
theorem diff_card (X : Data) (G H : Finset (Site X)) (hG : IsG (setup X) G)
    (hJ : JoinedG X G H) (i : Fin X.K) :
    ((G \ H).filter (fun p => p.1 = i)).card = 1 := by
  classical
  have hsub : (G ∩ H).filter (fun p => p.1 = i) ⊆ G.filter (fun p => p.1 = i) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : (G \ H).filter (fun p => p.1 = i) =
      G.filter (fun p => p.1 = i) \ (G ∩ H).filter (fun p => p.1 = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hg : (G.filter (fun p => p.1 = i)).card = X.J + 1 := hG i
  have hj : ((G ∩ H).filter (fun p => p.1 = i)).card = X.J := hJ i
  rw [heq, Finset.card_sdiff_of_subset hsub, hg, hj]
  omega

/-- The joined intersection is an omission of its first list. -/
theorem omission (X : Data) (G H : Finset (Site X)) (hG : IsG (setup X) G)
    (hJ : JoinedG X G H) : IsOmission X G (DprodG X G H) := by
  classical
  have h : ∀ i : Fin X.K, ∃ a : Site X, (G \ H).filter (fun p => p.1 = i) = {a} :=
    fun i => Finset.card_eq_one.1 (diff_card X G H hG hJ i)
  choose o ho using h
  have hmem : ∀ i, o i ∈ G \ H ∧ (o i).1 = i := by
    intro i
    have hm : o i ∈ (G \ H).filter (fun p => p.1 = i) := by
      rw [ho i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 hm
  have himg : G \ H = Finset.univ.image o := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hq
      refine ⟨q.1, ?_⟩
      have hm : q ∈ (G \ H).filter (fun p => p.1 = q.1) := Finset.mem_filter.2 ⟨hq, rfl⟩
      rw [ho] at hm
      exact (Finset.mem_singleton.1 hm).symm
    · rintro ⟨i, rfl⟩
      exact (hmem i).1
  refine ⟨o, fun i => ⟨(Finset.mem_sdiff.1 (hmem i).1).1, (hmem i).2⟩, ?_⟩
  have key : G ∩ H = G \ Finset.univ.image o := by
    rw [← himg]
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  unfold DprodG
  rw [key]

theorem env_zero (k : Kern) (z z' : Vec) (Dd a b : ℕ)
    (hh : ¬ (k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0)) : env k z z' Dd a b = 0 := by
  unfold env
  by_cases hd : (Dd : ℤ) ∣ det z z'
  · rw [ite_eq_left hd, ite_eq_right hh]
    simp
  · rw [ite_eq_right hd]

theorem envNu_zero (k : Kern) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ)
    (hh : ¬ (k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0)) : envNu k ν z z' Dd a b = 0 := by
  unfold envNu
  by_cases hd : (Dd : ℤ) ∣ det z z'
  · rw [ite_eq_left hd, ite_eq_right hh]
    simp
  · rw [ite_eq_right hd]

theorem raw_zero (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ)
    (hn : NoOmissionWindow461 X k) : kNuRaw X k ν A B = 0 := by
  classical
  funext s t
  unfold kNuRaw
  by_cases hj : JoinedG X (grpA s) (grpA t)
  · rw [ite_eq_left hj]
    have ho := omission X (grpA s) (grpA t) s.2.1 hj
    have hh := hn (grpA s) s.2.1 _ ho
    rw [PsiRawNu, envNu_zero k ν _ _ _ _ _ hh]
    simp
  · rw [ite_eq_right hj]
    rfl

theorem comp_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (hn : NoOmissionWindow461 X k) : kNuComp X k L A0 ν A B = 0 := by
  classical
  funext s t
  unfold kNuComp
  by_cases hj : JoinedG X (grpA s) (grpA t)
  · rw [ite_eq_left hj]
    have ho := omission X (grpA s) (grpA t) s.2.1 hj
    have hh := hn (grpA s) s.2.1 _ ho
    rw [PsiCompNu, envNu_zero k ν _ _ _ _ _ hh]
    simp
  · rw [ite_eq_right hj]
    rfl

theorem arith_matrix_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (hn : NoOmissionWindow461 X k) : AAnu X k L A0 ν A B = 0 := by
  classical
  have hr := raw_zero X k ν A B hn
  have hc := comp_zero X k L A0 ν A B hn
  funext s t
  simp [AAnu, KK, hr, hc]

theorem arith_moment_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (n : ℕ)
    (hn : NoOmissionWindow461 X k) (hnp : n ≠ 0) : momentA X k L A0 ν A B n = 0 := by
  classical
  have ha := arith_matrix_zero X k L A0 ν A B hn
  simp [momentA, ha, zero_pow hnp]

theorem model_matrix_zero (X : Data) (k : Kern) (hn : NoOmissionWindow461 X k) :
    AAAof (setup X) (Good X k) (kPsi X k) = 0 := by
  classical
  funext s t
  unfold AAAof
  by_cases hh : Joined (setup X) s t ∧ Good X k s ∧ Good X k t
  · rw [ite_eq_left hh]
    have hj : JoinedG X (grp s) (grp t) := hh.1
    have ho := omission X (grp s) (grp t) s.2 hj
    have hno := hn (grp s) s.2 _ ho
    change ¬ (k.d0 ≤ (Dprod X s t : ℝ) ∧ (Dprod X s t : ℝ) < 2 * k.d0) at hno
    rw [kPsi, Psi, env_zero k _ _ _ _ _ hno]
    simp
  · rw [ite_eq_right hh]
    rfl

theorem model_sum_zero (X : Data) (k : Kern) (n : ℕ)
    (hn : NoOmissionWindow461 X k) (hnp : n ≠ 0) : sumG X k n = 0 := by
  classical
  have ha := model_matrix_zero X k hn
  simp [sumG, ha, momentG, Aom, zero_pow hnp]

end EdgeProof461

theorem emptyWindow461 : EmptyWindow461 := by
  classical
  intro X k ν A B L A0 n hn hn1
  have hn0 : n ≠ 0 := by omega
  refine ⟨EdgeProof461.arith_moment_zero X k L A0 ν A B n hn hn0, ?_, ?_⟩
  · intro T s t0 r Xr hroot
    rcases hroot with ⟨Z, W, hZ, rfl⟩
    apply EdgeProof461.model_sum_zero _ k n _ hn0
    exact hn
  · intro T Xf hf
    have hz : ∀ p ∈ rootBox, sumG (Xf p.1 p.2.1 p.2.2) k n = 0 := by
      intro p hp
      rcases hp with ⟨hs, ht, hr⟩
      rcases hf p.1 p.2.1 p.2.2 hs.1 hs.2 ht.1 ht.2 hr.1 hr.2 with ⟨Z, W, hZ, hX⟩
      rw [hX]
      apply EdgeProof461.model_sum_zero _ k n _ hn0
      exact hn
    have hEq : Set.EqOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k n)
        (fun _ => (0 : ℝ)) rootBox := hz
    constructor
    · exact (integrableOn_congr_fun hEq (measurableSet_Icc.prod
          (measurableSet_Icc.prod measurableSet_Ico))).2 integrableOn_zero
    · have hm : MeasurableSet rootBox := measurableSet_Icc.prod
          (measurableSet_Icc.prod measurableSet_Ico)
      calc
        (∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k n) = ∫ _p in rootBox, (0 : ℝ) :=
          setIntegral_congr_fun hm hEq
        _ = 0 := by simp

end EngineRoot
