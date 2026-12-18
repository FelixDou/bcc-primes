import BoundaryScalar524

set_option backward.isDefEq.respectTransparency false

namespace BoundaryProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

abbrev Selector (X : Data) := Fin X.K → Site X
abbrev Tuple (X : Data) := Fin X.K → ℕ
abbrev Subsets (X : Data) := {I : Finset (Fin X.K) // I.Nonempty}

noncomputable def O (X : Data) (G : Finset (Site X)) : Finset (Selector X) :=
  Fintype.piFinset (fun i => G.filter (fun q => q.1=i))

noncomputable def D (X : Data) (G : Finset (Site X)) (o : Selector X) : ℕ :=
  ∏ i : Fin X.K, ∏ q ∈ (G.filter (fun q => q.1=i)).erase (o i), Dirty.val q

theorem O_card (X : Data) (G : Finset (Site X)) (hG : IsG (setup X) G) :
    (O X G).card = (X.J+1)^X.K := by
  unfold O
  rw [Fintype.card_piFinset]
  simp only [show ∀ i : Fin X.K, (G.filter (fun q => q.1=i)).card = X.J+1 from hG]
  simp

theorem omission_represented (X : Data) (G : Finset (Site X)) (d : ℕ)
    (hd : IsOmission X G d) : ∃ o ∈ O X G, d = D X G o := by
  obtain ⟨o,ho,rfl⟩ := hd
  have hom : o ∈ O X G := Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr (ho i))
  refine ⟨o,hom,?_⟩
  rw [← prod_fiberwise (G \ univ.image o) (fun q : Site X => q.1) Dirty.val]
  apply prod_congr rfl
  intro i _
  congr 1
  ext q
  constructor
  · intro h
    have hq := mem_filter.mp h
    have hn : q ≠ o i := by
      intro he
      exact (mem_sdiff.mp hq.1).2 (mem_image.mpr ⟨i,mem_univ i,he.symm⟩)
    exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨(mem_sdiff.mp hq.1).1,hq.2⟩⟩
  · intro h
    obtain ⟨hn,hq⟩ := mem_erase.mp h
    obtain ⟨hqG,hqi⟩ := mem_filter.mp hq
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨hqG,?_⟩,hqi⟩
    intro hmem
    obtain ⟨j,_,hj⟩ := mem_image.mp hmem
    have : j=i := by rw [← (ho j).2,hj,hqi]
    subst j
    exact hn hj.symm

theorem D_bound (X : Data) (G : Finset (Site X)) (c : ℝ)
    (hG : IsG (setup X) G)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (o : Selector X) (ho : o ∈ O X G) :
    (D X G o:ℝ) ≤ Real.exp ((X.J:ℝ)*H X c) := by
  have hm := Fintype.mem_piFinset.mp ho
  unfold D
  push_cast
  calc (∏ i : Fin X.K, ∏ q ∈ (G.filter (fun q => q.1=i)).erase (o i), (Dirty.val q:ℝ))
      ≤ ∏ i : Fin X.K, Real.exp (c*X.w i)^X.J := by
        apply prod_le_prod₀
        · intro i _
          exact prod_nonneg fun _ _ => Nat.cast_nonneg _
        · intro i _
          have hcard : ((G.filter (fun q => q.1=i)).erase (o i)).card = X.J := by
            rw [card_erase_of_mem (hm i)]
            have h := hG i
            change (G.filter (fun q => q.1=i)).card = X.J+1 at h
            omega
          calc (∏ q ∈ (G.filter (fun q => q.1=i)).erase (o i), (Dirty.val q:ℝ))
              ≤ ∏ _q ∈ (G.filter (fun q => q.1=i)).erase (o i), Real.exp (c*X.w i) := by
                apply prod_le_prod₀
                · intro q _; exact Nat.cast_nonneg _
                · intro q hq
                  have hqi := (mem_filter.mp (mem_of_mem_erase hq)).2
                  have hh := hP q.1 (Dirty.val q) q.2.property
                  simpa only [hqi] using hh
            _ = _ := by rw [prod_const,hcard]
    _ = _ := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      exact (mul_sum univ _ _).symm

theorem P_card_bound (X : Data) (c : ℝ)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i)) (i : Fin X.K) :
    ((P X i).card:ℝ) ≤ Real.exp (c*X.w i) := by
  have hsub : P X i ⊆ Icc 1 ⌊Real.exp (c*X.w i)⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le,(Nat.le_floor_iff (Real.exp_pos _).le).mpr (hP i p hp)⟩
  have hc : (P X i).card ≤ ⌊Real.exp (c*X.w i)⌋₊ := by
    simpa using card_le_card hsub
  exact (show ((P X i).card:ℝ) ≤ (⌊Real.exp (c*X.w i)⌋₊:ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le (Real.exp_pos _).le)

theorem tuple_card_bound (X : Data) (c : ℝ)
    (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (I : Finset (Fin X.K)) (s : Fin X.K) :
    ((TfTuples X I).card:ℝ) * ((ZTuples X I s).card:ℝ)^2 ≤ Real.exp (2*H X c) := by
  have hT : (TfTuples X I).card = ∏ i : Fin X.K, if i∈I then 1 else (P X i).card := by
    unfold TfTuples
    rw [Fintype.card_piFinset]
    apply prod_congr rfl
    intro i _
    split_ifs <;> simp
  have hZ : (ZTuples X I s).card = ∏ i : Fin X.K,
      if i∈I ∧ i≠s then (P X i).card else 1 := by
    unfold ZTuples
    rw [Fintype.card_piFinset]
    apply prod_congr rfl
    intro i _
    split_ifs <;> simp
  rw [hT,hZ]
  push_cast
  rw [← prod_pow, ← prod_mul_distrib]
  calc (∏ i : Fin X.K, (if i∈I then (1:ℝ) else ((P X i).card:ℝ)) *
      (if i∈I ∧ i≠s then ((P X i).card:ℝ) else 1)^2)
      ≤ ∏ i : Fin X.K, Real.exp (c*X.w i)^2 := by
        apply prod_le_prod₀
        · intro i _; positivity
        · intro i _
          have h1 : 1 ≤ Real.exp (c*X.w i) := Real.one_le_exp_iff.mpr (hc i)
          have hcard := P_card_bound X c hP i
          by_cases hi : i∈I
          · simp only [hi,ite_eq_left,true_and,one_mul]
            split_ifs
            · exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
            · nlinarith
          · simp [hi]
            nlinarith
    _ = _ := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      exact (mul_sum univ _ _).symm

theorem tuple_product_bound (X : Data) (c : ℝ)
    (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (I : Finset (Fin X.K)) (s : Fin X.K) (x y : Tuple X)
    (hx : x ∈ TfTuples X I) (hy : y ∈ ZTuples X I s) :
    ((∏ i, y i : ℕ):ℝ) * ((∏ i, x i : ℕ):ℝ) ≤ Real.exp (H X c) := by
  push_cast
  rw [← prod_mul_distrib]
  calc
    (∏ i : Fin X.K, (y i:ℝ)*(x i:ℝ)) ≤ (∏ i : Fin X.K, Real.exp (c*X.w i)) := by
      apply prod_le_prod₀
      · intro i _; positivity
      · intro i _
        have hxi := Fintype.mem_piFinset.mp hx i
        have hyi := Fintype.mem_piFinset.mp hy i
        have h1 : 1 ≤ Real.exp (c*X.w i) := Real.one_le_exp_iff.mpr (hc i)
        by_cases hi : i∈I
        · simp [hi] at hxi
          rw [hxi,Nat.cast_one,mul_one]
          by_cases hs : i≠s
          · simp [hi,hs] at hyi
            exact hP i _ hyi
          · simp [hi,hs] at hyi
            simpa only [hyi,Nat.cast_one] using h1
        · simp [hi] at hxi
          simp [hi] at hyi
          rw [hyi,Nat.cast_one,one_mul]
          exact hP i _ hxi
    _ = _ := (Real.exp_sum _ _).symm

end BoundaryProof524
