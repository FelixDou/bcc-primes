import KernelFibres532
import KernelScalars532

namespace KernelRows532
open Count Dirty RootEdge487 KernelFibres532 KernelScalars532
open scoped BigOperators

lemma sum_one_fibre {ρ : ℝ} (Z : PositionSet ρ) (f : Vec → ℝ) (M : ℝ) (j : ℤ)
    (hM : 0 ≤ M) (hf : ∀ z ∈ Z.points, f z ≤ M)
    (hs : ∀ z ∈ Z.points, f z ≠ 0 → z.2 = j) :
    (∑ z ∈ Z.points, f z) ≤ 16 * M := by
  classical
  have he : (∑ z ∈ Z.points, f z) =
      ∑ z ∈ Z.points.filter (fun z => z.2 = j), f z := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    split_ifs with h
    · rfl
    · exact not_not.mp (fun hn => h (hs z hz hn))
  rw [he]
  calc
    (∑ z ∈ Z.points.filter (fun z => z.2 = j), f z) ≤
        ∑ z ∈ Z.points.filter (fun z => z.2 = j), M := by
      apply Finset.sum_le_sum
      intro z hz
      exact hf z (Finset.mem_filter.mp hz).1
    _ = ((Z.points.filter (fun z => z.2 = j)).card : ℝ) * M := by simp
    _ ≤ 16 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_card Z j) hM

lemma sum_many_fibres {ρ : ℝ} (Z : PositionSet ρ) (f : Vec → ℝ) (M : ℝ)
    (I : Finset ℤ) (D : ℤ) (hM : 0 ≤ M)
    (hpos : ∀ z, 0 ≤ f z) (hf : ∀ z ∈ Z.points, f z ≤ M)
    (hs : ∀ z ∈ Z.points, f z ≠ 0 → ∃ u ∈ I, z.2 = D * u) :
    (∑ z ∈ Z.points, f z) ≤ (I.card : ℝ) * (16 * M) := by
  classical
  calc
    (∑ z ∈ Z.points, f z) ≤
        ∑ z ∈ Z.points, ∑ u ∈ I, if z.2 = D * u then f z else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases hh : f z = 0
      · rw [hh]
        positivity
      · obtain ⟨u, hu, hz'⟩ := hs z hz hh
        calc
          f z = (if z.2 = D * u then f z else 0) := by rw [if_pos hz']
          _ ≤ ∑ u ∈ I, if z.2 = D * u then f z else 0 :=
            Finset.single_le_sum (f := fun v : ℤ => if z.2 = D * v then f z else 0)
              (fun v _ => by split_ifs <;> simp_all [hpos]) hu
    _ = ∑ u ∈ I, ∑ z ∈ Z.points.filter (fun z => z.2 = D * u), f z := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ u ∈ I, 16 * M := by
      apply Finset.sum_le_sum
      intro u hu
      calc
        (∑ z ∈ Z.points.filter (fun z => z.2 = D * u), f z) ≤
            ∑ z ∈ Z.points.filter (fun z => z.2 = D * u), M := by
          apply Finset.sum_le_sum
          intro z hz
          exact hf z (Finset.mem_filter.mp hz).1
        _ = ((Z.points.filter (fun z => z.2 = D * u)).card : ℝ) * M := by simp
        _ ≤ 16 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_card Z (D*u)) hM
    _ = (I.card : ℝ) * (16 * M) := by simp

lemma model_raw_bound (k : Kern) (ηm ψm : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm)
    (rev : Bool) (z : Vec) :
    ‖modelK k false rev e1 z D a b‖ ≤ ηm ^ 2 * max ψm 0 := by
  cases rev
  · exact raw_bound k ηm ψm D a b hD hη hψ e1 z
  · exact raw_bound k ηm ψm D b a hD hη hψ z e1

lemma model_raw_support (k : Kern) (D a b : ℕ) (rev : Bool) (z : Vec)
    (h : ‖modelK k false rev e1 z D a b‖ ≠ 0) :
    z.2 = (D : ℤ) * ((b : ℤ) - a) := by
  have hh : modelK k false rev e1 z D a b ≠ 0 := by simpa using h
  cases rev
  · have he := raw_nonzero k D a b e1 z hh
    simpa [det, e1] using he
  · have he := raw_nonzero k D b a z e1 hh
    simp only [det, e1, Prod.fst, Prod.snd, mul_zero, mul_one, zero_sub] at he
    linear_combination -he

lemma model_comp_bound (k : Kern) (ηm ψm C : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm)
    (hC : 0 ≤ C) (hc : ∀ n, ‖k.cmp n‖ ≤ C) (rev : Bool) (z : Vec) :
    ‖modelK k true rev e1 z D a b‖ ≤ (ηm ^ 2 * max ψm 0) * C := by
  cases rev
  · exact comp_bound k ηm ψm C D a b hD hη hψ hC hc e1 z
  · exact comp_bound k ηm ψm C D b a hD hη hψ hC hc z e1

lemma model_comp_support (k : Kern) (T0 : ℝ) (D a b : ℕ) (hY : 1 ≤ k.Y)
    (hψ : ∀ t, T0 < |t| → k.ψ1 t = 0) (rev : Bool) (z : Vec)
    (h : ‖modelK k true rev e1 z D a b‖ ≠ 0) :
    ∃ u : ℤ, z.2 = (D : ℤ) * u ∧ |(u : ℝ)| ≤ max T0 0 * k.Y := by
  have hh : modelK k true rev e1 z D a b ≠ 0 := by simpa using h
  cases rev
  · obtain ⟨hd, hb⟩ := comp_support k T0 D a b hY hψ e1 z hh
    refine ⟨det e1 z / D, ?_, hb⟩
    simpa [det, e1] using (Int.mul_ediv_cancel' hd).symm
  · obtain ⟨hd, hb⟩ := comp_support k T0 D b a hY hψ z e1 hh
    refine ⟨-(det z e1 / D), ?_, ?_⟩
    · have he := (Int.mul_ediv_cancel' hd).symm
      simp only [det, e1, Prod.fst, Prod.snd, mul_zero, mul_one, zero_sub] at he ⊢
      linear_combination -he
    · simpa using hb

end KernelRows532
