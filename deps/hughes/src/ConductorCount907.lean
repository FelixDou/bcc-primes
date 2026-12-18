import TypeIPlan

namespace Conductor907
open Classical Finset TypeI TypeIPlan
noncomputable section

theorem fiber_card_le (y r : ℕ) [NeZero y] (hr : r ∣ y) :
    ((univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => χ.conductor = r)).card ≤ r.totient := by
  have hr0 : r ≠ 0 := fun h => (NeZero.ne y) (Nat.eq_zero_of_zero_dvd (h ▸ hr))
  letI : NeZero r := ⟨hr0⟩
  have hs : (univ.filter (fun χ : DirichletCharacter ℂ y => χ.conductor = r)) ⊆
      univ.image (DirichletCharacter.changeLevel (R := ℂ) hr) := by
    intro χ hχ
    have he := (mem_filter.mp hχ).2
    have hf := χ.factorsThrough_conductor
    rw [he] at hf
    rcases hf with ⟨h, ψ, hψ⟩
    exact mem_image.mpr ⟨ψ, mem_univ _, hψ.symm⟩
  calc
    _ ≤ (univ.image (DirichletCharacter.changeLevel (R := ℂ) hr)).card := card_le_card hs
    _ ≤ Fintype.card (DirichletCharacter ℂ r) := card_image_le
    _ = r.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r

theorem low_card_le (y : ℕ) [NeZero y] (U : ℝ) (hU : 0 ≤ U) :
    (((univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => (χ.conductor : ℝ) ≤ U)).card : ℝ) ≤
        U * y.divisors.card := by
  let s := (univ : Finset (DirichletCharacter ℂ y)).filter
    (fun χ => (χ.conductor : ℝ) ≤ U)
  have hmap : (s : Set (DirichletCharacter ℂ y)).MapsTo
      DirichletCharacter.conductor y.divisors := by
    intro χ _
    exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne y⟩
  have hc := card_eq_sum_card_fiberwise hmap
  change (s.card : ℝ) ≤ _
  rw [hc, Nat.cast_sum]
  calc
    _ ≤ ∑ r ∈ y.divisors, U := by
      apply sum_le_sum
      intro r hr
      by_cases hru : (r : ℝ) ≤ U
      · have hsub : (s.filter (fun χ => χ.conductor = r)) ⊆
            univ.filter (fun χ : DirichletCharacter ℂ y => χ.conductor = r) := by
          intro χ hχ
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hχ).2⟩
        have hcard := (card_le_card hsub).trans
          (fiber_card_le y r (Nat.mem_divisors.mp hr).1)
        exact (Nat.cast_le.mpr (hcard.trans (Nat.totient_le r))).trans hru
      · have he : s.filter (fun χ => χ.conductor = r) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro χ hχ
          rcases mem_filter.mp hχ with ⟨hs, he⟩
          have hh := (mem_filter.mp hs).2
          exact hru (he ▸ hh)
        simpa only [he, card_empty, Nat.cast_zero] using hU
    _ = U * y.divisors.card := by simp [mul_comm]

theorem chunk_card_le (y : ℕ) [NeZero y] (R : ℝ) (hR : 0 ≤ R) :
    (((univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R)).card : ℝ) ≤
        2 * R * y.divisors.card := by
  have hs : (univ.filter (fun χ : DirichletCharacter ℂ y =>
      R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R)) ⊆
      univ.filter (fun χ => (χ.conductor : ℝ) ≤ 2 * R) := by
    intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hχ).2.2⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (low_card_le y (2 * R) (by positivity))

end
end Conductor907
