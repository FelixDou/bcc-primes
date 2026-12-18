import EngineBMarkovTools413

open scoped BigOperators ENNReal
open MeasureTheory Set Dirty Engine EngineBParts

namespace EngineBMarkov413

noncomputable def tupleWeight (X : Data) (I : Finset (Fin X.K)) (x : Fin X.K → ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹

noncomputable def exceptional (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) (r : ℝ) : Finset (Fin X.K → ℕ) := by
  classical
  exact (TfTuples X I).filter (fun x =>
    r ∈ tupleEvent (products X G I m) (∏ i, x i) (100 * Real.exp (-X.w m)))

noncomputable def localBad (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) : Set ℝ :=
  {r | Real.exp (-X.w m / 4) < ∑ x ∈ exceptional X G I m r, tupleWeight X I x}

theorem local_bound (hfreq : OneFrequency) (hweights : TupleWeights)
    (X : Data) (G : Finset (Site X)) (I : Finset (Fin X.K)) (m : Fin X.K) :
    volume (localBad X G I m) ≤
      ENNReal.ofReal (200 * ((products X G I m).card : ℝ) ^ 2 *
        Real.exp (-3 * X.w m / 4)) := by
  let S := products X G I m
  have h := weighted_markov (TfTuples X I) (tupleWeight X I)
    (hweights.2 X I).2.1 (hweights.2 X I).2.2.2
    (fun x => tupleEvent S (∏ i, x i) (100 * Real.exp (-X.w m)))
    (fun x _ => tupleEvent_measurable _ _ _)
    ((S.card : ℝ) ^ 2 * (2 * (100 * Real.exp (-X.w m))))
    (Real.exp (-X.w m / 4)) (Real.exp_pos _)
    (fun x hx => tupleEvent_bound hfreq S _ ((hweights.2 X I).1 x hx) _)
  have he : ((S.card : ℝ) ^ 2 * (2 * (100 * Real.exp (-X.w m)))) /
      Real.exp (-X.w m / 4) =
      200 * (S.card : ℝ) ^ 2 * Real.exp (-3 * X.w m / 4) := by
    calc
      _ = 200 * (S.card : ℝ) ^ 2 *
          (Real.exp (-X.w m) / Real.exp (-X.w m / 4)) := by ring
      _ = _ := by
        rw [← Real.exp_sub]
        congr 2
        ring
  rw [he] at h
  exact h

theorem good_outside (hom : OmissionCount)
    (X : Data) (G : Finset (Site X)) (I : Finset (Fin X.K)) (hI : I.Nonempty)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : r ∉ localBad X G I (I.max' hI)) :
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-X.w (I.max' hI) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E →
        ∀ Dd Dd' : ℕ, IsOmission X G Dd → IsOmission X G Dd' →
        ∀ y ∈ ZTuples X I (I.max' hI), ∀ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i →
            100 * Real.exp (-X.w (I.max' hI)) ≤
              dZ ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
                (∏ i, x i : ℕ) * r) := by
  classical
  refine ⟨exceptional X G I (I.max' hI) r, Finset.filter_subset _ _, ?_, ?_⟩
  · exact le_of_not_gt hr
  · intro x hx hxe Dd Dd' hD hD' y hy y' hy' hne
    by_contra hlt
    apply hxe
    apply Finset.mem_filter.mpr
    refine ⟨hx, ?_⟩
    have ha : Dd * ∏ i, y i ∈ products X G I (I.max' hI) := by
      exact Finset.mem_image.mpr ⟨(Dd, y),
        Finset.mem_product.mpr ⟨((hom.1 X G).1 Dd).mpr hD, hy⟩, rfl⟩
    have hb : Dd' * ∏ i, y' i ∈ products X G I (I.max' hI) := by
      exact Finset.mem_image.mpr ⟨(Dd', y'),
        Finset.mem_product.mpr ⟨((hom.1 X G).1 Dd').mpr hD', hy'⟩, rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨Dd * ∏ i, y i, Set.mem_iUnion.mpr ⟨ha, ?_⟩⟩
    apply Set.mem_iUnion.mpr
    refine ⟨Dd' * ∏ i, y' i, Set.mem_iUnion.mpr ⟨hb, ?_⟩⟩
    simp only [ite_eq_right hne]
    refine ⟨hr0, hr1, ?_⟩
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, mul_assoc] using
      (le_of_lt (lt_of_not_ge hlt))

theorem main (hfreq : OneFrequency) (hom : OmissionCount) (hweights : TupleWeights) :
    Test2Markov := by
  classical
  intro X G M _hM hlocal
  let b : Finset (Fin X.K) → Set ℝ := fun I =>
    if hI : I.Nonempty then localBad X G I (I.max' hI) else ∅
  have hsub : {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} ⊆ ⋃ I, b I := by
    intro r hr
    by_contra hn
    apply hr.2.2
    intro I hI
    apply good_outside hom X G I hI r hr.1 hr.2.1
    intro hbad
    exact hn (Set.mem_iUnion.mpr ⟨I, by simpa [b, hI] using hbad⟩)
  have hb (I : Finset (Fin X.K)) : volume (b I) ≤ ENNReal.ofReal M := by
    by_cases hI : I.Nonempty
    · simpa [b, hI] using
        (local_bound hfreq hweights X G I (I.max' hI)).trans
          (ENNReal.ofReal_le_ofReal (hlocal I hI))
    · simp [b, hI]
  calc
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} ≤ volume (⋃ I, b I) :=
      measure_mono hsub
    _ ≤ ∑ I, volume (b I) := measure_iUnion_fintype_le volume b
    _ ≤ ∑ I : Finset (Fin X.K), ENNReal.ofReal M := Finset.sum_le_sum (fun I _ => hb I)
    _ = ENNReal.ofReal ((2 : ℝ) ^ X.K * M) := by
      simp [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul]

end EngineBMarkov413
