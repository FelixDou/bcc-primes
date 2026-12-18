import MvPlan

namespace MVptsProof666
open MeasureTheory

/-- Half-open intervals avoid double counting at exact spacing one. -/
theorem half_intervals_disjoint (s t : ℝ) (h : 1 ≤ |s - t|) :
    Disjoint (Set.Ioc (s - 1/2) (s + 1/2)) (Set.Ioc (t - 1/2) (t + 1/2)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases le_abs.mp h with h | h <;> rcases hx with ⟨hx1,hx2⟩ <;>
    rcases hy with ⟨hy1,hy2⟩ <;> linarith

/-- Sum integrals over the unit neighborhoods, then enlarge the union. -/
theorem sum_half_integrals (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (T0 T : ℝ) (pts : Finset ℝ) (hT : 0 ≤ T)
    (hmem : ∀ t ∈ pts, T0 ≤ t ∧ t ≤ T0 + T)
    (hsep : ∀ t ∈ pts, ∀ t' ∈ pts, t ≠ t' → 1 ≤ |t - t'|) :
    (∑ t ∈ pts, ∫ x in (t - 1/2)..(t + 1/2), f x) ≤
      ∫ x in (T0 - 1/2)..(T0 + T + 1/2), f x := by
  have hdis : (↑pts : Set ℝ).Pairwise
      (Function.onFun Disjoint (fun t => Set.Ioc (t - 1/2) (t + 1/2))) := by
    intro s hs t ht hst
    exact half_intervals_disjoint s t (hsep s hs t ht hst)
  have hsub : (⋃ t ∈ pts, Set.Ioc (t - 1/2) (t + 1/2)) ⊆
      Set.Ioc (T0 - 1/2) (T0 + T + 1/2) := by
    apply Set.iUnion_subset
    intro t
    apply Set.iUnion_subset
    intro ht x hx
    rcases hmem t ht with ⟨hlo, hhi⟩
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    _ = ∑ t ∈ pts, ∫ x in Set.Ioc (t - 1/2) (t + 1/2), f x := by
      apply Finset.sum_congr rfl
      intro t ht
      exact intervalIntegral.integral_of_le (by linarith)
    _ = ∫ x in ⋃ t ∈ pts, Set.Ioc (t - 1/2) (t + 1/2), f x :=
      (integral_biUnion_finset pts (fun _ _ => measurableSet_Ioc) hdis
        (fun _ _ => hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).symm
    _ ≤ ∫ x in Set.Ioc (T0 - 1/2) (T0 + T + 1/2), f x :=
      setIntegral_mono_set
        (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hsub)
    _ = _ := (intervalIntegral.integral_of_le (by linarith)).symm

end MVptsProof666
