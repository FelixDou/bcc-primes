import EngineBParts

namespace ProductProof415
open scoped BigOperators
open Dirty Engine EngineBParts

theorem products_empty (X : Data) (G : Finset (Site X)) (m : Fin X.K) :
    products X G ∅ m = omissions X G := by
  classical
  ext a
  simp [products, ZTuples, Fintype.piFinset_singleton, Finset.product_eq_sprod]

theorem products_mem (ho : OmissionCount) (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) (a : ℕ) :
    a ∈ products X G I m ↔
      ∃ d, IsOmission X G d ∧ ∃ y ∈ ZTuples X I m, a = d * ∏ i, y i := by
  classical
  simp only [products, Finset.product_eq_sprod, Finset.mem_image, Prod.exists, Finset.mem_product]
  constructor
  · rintro ⟨d, y, ⟨hd, hy⟩, ha⟩
    exact ⟨d, (ho.1 X G).1 d |>.mp hd, y, hy, ha.symm⟩
  · rintro ⟨d, hd, y, hy, ha⟩
    exact ⟨d, y, ⟨(ho.1 X G).1 d |>.mpr hd, hy⟩, ha.symm⟩

theorem band_card (X : Data) (c : ℝ)
    (hb : ∀ i : Fin X.K,
      X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (i : Fin X.K) : ((P X i).card : ℝ) ≤ Real.exp (c * X.w i) := by
  have hs : P X i ⊆ Finset.Icc 1 ⌊Real.exp (c * X.w i)⌋₊ := by
    intro p hp
    obtain ⟨hp, hpprime⟩ := Finset.mem_filter.mp hp
    rw [hb i] at hp
    have hu := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨hpprime.one_lt.le, by omega⟩
  calc
    ((P X i).card : ℝ) ≤ ((Finset.Icc 1 ⌊Real.exp (c * X.w i)⌋₊).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hs)
    _ = (⌊Real.exp (c * X.w i)⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ Real.exp (c * X.w i) := Nat.floor_le (Real.exp_pos _).le

theorem z_card (X : Data) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ i, 0 ≤ X.w i)
    (hb : ∀ i, ((P X i).card : ℝ) ≤ Real.exp (c * X.w i))
    (I : Finset (Fin X.K)) (hI : I.Nonempty) :
    ((ZTuples X I (I.max' hI)).card : ℝ) ≤
      Real.exp (c * ∑ i ∈ Finset.univ.filter (fun i : Fin X.K => i < I.max' hI), X.w i) := by
  classical
  rw [ZTuples, Fintype.card_piFinset, Nat.cast_prod, Finset.mul_sum,
    Real.exp_sum, Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro i _
    positivity
  · intro i _
    by_cases h : i ∈ I ∧ i ≠ I.max' hI
    · have hi : i < I.max' hI := lt_of_le_of_ne (Finset.le_max' I i h.1) h.2
      simp only [ite_eq_left h, ite_eq_left hi]
      exact hb i
    · simp only [ite_eq_right h, Finset.card_singleton, Nat.cast_one]
      split_ifs
      · exact Real.one_le_exp (mul_nonneg hc (hw i))
      · rfl

theorem products_card (ho : OmissionCount) (X : Data) (G : Finset (Site X))
    (hG : Reg.IsG (setup X) G) (I : Finset (Fin X.K)) (m : Fin X.K) :
    ((products X G I m).card : ℝ) ≤
      ((X.J + 1 : ℕ) : ℝ) ^ X.K * ((ZTuples X I m).card : ℝ) := by
  classical
  calc
    ((products X G I m).card : ℝ) ≤
        (((omissions X G).product (ZTuples X I m)).card : ℝ) :=
      Nat.cast_le.mpr Finset.card_image_le
    _ = ((omissions X G).card : ℝ) * ((ZTuples X I m).card : ℝ) := by
      rw [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
    _ ≤ ((X.J + 1 : ℕ) : ℝ) ^ X.K * ((ZTuples X I m).card : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (ho.1 X G).2.2 hG

end ProductProof415
