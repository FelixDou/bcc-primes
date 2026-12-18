import MvPlan

namespace SparseCount672

/-- Only the interval witnesses are needed for the small branch. -/
theorem interval_card (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ)
    (hS : ∀ n ∈ S, ∃ t : ℝ,
      (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y) :
    (S.card : ℝ) ≤ 2 * Y + 2 := by
  have hsub : S ⊆ Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋ := by
    intro n hn
    obtain ⟨t, hnt, htn, ht⟩ := hS n hn
    obtain ⟨htlo, hthi⟩ := abs_le.mp ht
    exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr (by linarith),
      Int.le_floor.mpr (hnt.trans hthi)⟩
  have hab : ⌊-Y - 1⌋ ≤ ⌊Y⌋ := Int.floor_mono (by linarith : -Y - 1 ≤ Y)
  have hc : ((Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋).card : ℝ) =
      (⌊Y⌋ : ℝ) - (⌊-Y - 1⌋ : ℝ) := by
    exact_mod_cast Int.card_Ioc_of_le _ _ hab
  have hfhi := Int.floor_le Y
  have hflo := Int.lt_floor_add_one (-Y - 1)
  have hcard : (S.card : ℝ) ≤ ((Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [hc] at hcard
  linarith

/-- Positivity of the indices excludes zero, the only extra natural below a cutoff. -/
theorem positive_finset_card (q : ℝ) (hq : 0 ≤ q) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ q) : (A.card : ℝ) ≤ q := by
  have hsub : A ⊆ Finset.Icc 1 ⌊q⌋₊ := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨(hA a ha).1, (Nat.le_floor_iff hq).mpr (hA a ha).2⟩
  have hc : A.card ≤ ⌊q⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (show (A.card : ℝ) ≤ (⌊q⌋₊ : ℝ) by exact_mod_cast hc).trans (Nat.floor_le hq)

/-- A natural floor, rather than a ceiling, gives the required support and length bounds. -/
theorem cutoff (q T : ℝ) (hq : 1 < q) (hT : q ≤ T) (A : Finset ℕ)
    (hA : ∀ a ∈ A, (a : ℝ) ≤ q) :
    ∃ j N : ℕ, 1 ≤ j ∧ q ^ j ≤ T ∧ T < q ^ (j + 1) ∧
      1 ≤ N ∧ (N : ℝ) ≤ T ∧ (∀ a ∈ A, a ^ j ≤ N) := by
  obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near (hq.le.trans hT) hq
  have hj : 1 ≤ j := by
    by_contra hj
    have hj0 : j = 0 := by omega
    subst j
    have hbad : T < q := by simpa using hjhi
    exact hbad.not_ge hT
  have hqj : 1 ≤ q ^ j := one_le_pow₀ hq.le
  refine ⟨j, ⌊q ^ j⌋₊, hj, hjlo, hjhi, ?_, (Nat.floor_le (by positivity)).trans hjlo, ?_⟩
  · exact (Nat.le_floor_iff (by positivity)).mpr (by simpa using hqj)
  · intro a ha
    apply (Nat.le_floor_iff (by positivity)).mpr
    simpa only [Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg a) (hA a ha) j

end SparseCount672
