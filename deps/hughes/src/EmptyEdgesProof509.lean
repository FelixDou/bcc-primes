import RootEdgeEmptyEdges487

namespace RootEdgeProof509
open Reg Count Dirty Engine EngineRoot RootEdge487

theorem intersection_omission (X : Data) (G H : Finset (Site X))
    (hG : IsG (setup X) G) (hjoin : JoinedG X G H) :
    IsOmission X G (DprodG X G H) := by
  classical
  have single : ∀ i : Fin X.K,
      ∃ q : Site X, (G \ H).filter (fun q => q.1 = i) = {q} := by
    intro i
    apply Finset.card_eq_one.mp
    have subset : (G ∩ H).filter (fun q => q.1 = i) ⊆
        G.filter (fun q => q.1 = i) := by
      intro q hq
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hq).1).1,
          (Finset.mem_filter.mp hq).2⟩
    have difference : (G \ H).filter (fun q => q.1 = i) =
        G.filter (fun q => q.1 = i) \ (G ∩ H).filter (fun q => q.1 = i) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hcardG : (G.filter (fun q => q.1 = i)).card = X.J + 1 := hG i
    have hcardI : ((G ∩ H).filter (fun q => q.1 = i)).card = X.J := hjoin i
    rw [difference, Finset.card_sdiff_of_subset subset, hcardG, hcardI]
    omega
  choose o ho using single
  have chosen (i : Fin X.K) : o i ∈ G ∧ o i ∉ H ∧ (o i).1 = i := by
    have h : o i ∈ (G \ H).filter (fun q => q.1 = i) := by
      rw [ho i]
      exact Finset.mem_singleton_self _
    simpa only [Finset.mem_filter, Finset.mem_sdiff, and_assoc] using h
  have remove : G \ Finset.univ.image o = G ∩ H := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_inter]
    constructor
    · rintro ⟨hqG, hq⟩
      refine ⟨hqG, ?_⟩
      by_contra hqH
      have member : q ∈ (G \ H).filter (fun p => p.1 = q.1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqG, hqH⟩, rfl⟩
      rw [ho q.1, Finset.mem_singleton] at member
      exact hq ⟨q.1, member.symm⟩
    · rintro ⟨hqG, hqH⟩
      refine ⟨hqG, ?_⟩
      rintro ⟨i, hi⟩
      exact (chosen i).2.1 (hi.symm ▸ hqH)
  refine ⟨o, ?_, ?_⟩
  · intro i
    exact ⟨(chosen i).1, (chosen i).2.2⟩
  · change DprodG X G H = ∏ q ∈ G \ Finset.univ.image o, val q
    rw [remove]
    rfl

theorem kernels_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (hw : NoOmissionWindow461 X k) (s t : AState X A B) :
    kNuRaw X k ν A B s t = 0 ∧ kNuComp X k L A0 ν A B s t = 0 := by
  classical
  by_cases hj : JoinedG X (grpA s) (grpA t)
  · have no_window := hw (grpA s) s.property.1 (DprodG X (grpA s) (grpA t))
      (intersection_omission X (grpA s) (grpA t) s.property.1 hj)
    have he : envNu k ν (posA s) (posA t) (DprodG X (grpA s) (grpA t))
        (aprodG X (grpA s) (grpA t)) (bprodG X (grpA s) (grpA t)) = 0 := by
      unfold envNu
      simp only [ite_eq_right no_window, mul_zero, zero_mul, ite_self]
    simp only [kNuRaw, kNuComp, ite_eq_left hj, PsiRawNu, PsiCompNu, he,
      Complex.ofReal_zero, zero_mul, mul_zero, and_self]
  · simp only [kNuRaw, kNuComp, ite_eq_right hj, and_self]

theorem arithK_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (hw : NoOmissionWindow461 X k) (comp rev : Bool) (s t : AState X A B) :
    arithK X k L A0 ν A B comp rev s t = 0 := by
  have hst := kernels_zero X k L A0 ν A B hw s t
  have hts := kernels_zero X k L A0 ν A B hw t s
  cases comp <;> cases rev <;> simp_all only [arithK, Bool.false_eq_true,
    ite_false, ite_true]

theorem emptyEdges : EmptyEdges := by
  classical
  intro X k L A0 ν A B hw comp rev
  unfold oneMass
  simp only [arithK_zero X k L A0 ν A B hw, norm_zero, zero_mul,
    Finset.sum_const_zero, mul_zero]

end RootEdgeProof509
