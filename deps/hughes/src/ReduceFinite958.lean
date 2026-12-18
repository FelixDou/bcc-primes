import ReduceCore958

noncomputable section
open Finset Real ReduceProbe951
namespace ReduceCore958

def affineNat (fa : ℕ) (ν : ℤ) (n : ℕ) : ℕ := ((fa : ℤ) * n + ν).toNat

/-- The exact exceptional-set reduction, with all asymptotic quantities still exposed. -/
theorem reduce_finite (hFb : CofPlan.FbTau) (x κ : ℝ) (fa : ℕ) (ν : ℤ) (X : Dirty.Data) (ξ γ g g0 : ℕ → ℂ)
    (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) (hMob : Cof.MobType x κ g g0)
    (hpos : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 1 ≤ affineNat fa ν n) :
    ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        g n * TypeI.Fb X ξ γ (affineNat fa ν n)) - reducedSum x κ fa ν X ξ γ g0‖ ^ 2 ≤
      (((smoothBad ⌊2 * x⌋₊ (exp (log x ^ (1 - κ))) (x ^ (1 / 100 : ℝ))).card +
        (roughBad ⌊2 * x⌋₊ (exp (log x ^ (1 - κ)))).card : ℕ) : ℝ) *
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((affineNat fa ν n).divisors.card : ℝ) ^ 2 := by
  classical
  let Z := exp (log x ^ (1 - κ))
  let E := x ^ (1 / 100 : ℝ)
  let M := ⌊2 * x⌋₊
  let I := Ioc ⌊x⌋₊ M
  let B := I.filter (fun n => E < (ArcsAL.sPart Z n : ℝ) ∨ ¬ Squarefree (ArcsAL.rPart Z n))
  let F : ℕ → ℂ := fun n => TypeI.Fb X ξ γ (affineNat fa ν n)
  have hI : I ⊆ Icc 1 M := by
    intro n hn
    have h := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, h.2⟩
  have hB : B ⊆ Icc 1 M := (filter_subset _ _).trans hI
  have heq : (∑ n ∈ Ioc ⌊x⌋₊ M, g n * F n) - reducedSum x κ fa ν X ξ γ g0 =
      ∑ n ∈ B, g n * F n := by
    unfold reducedSum
    rw [← sum_sub_distrib]
    dsimp [B]
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp (hI hn)).1
    by_cases hs : (ArcsAL.sPart Z n : ℝ) ≤ E
    · by_cases hsq : Squarefree (ArcsAL.rPart Z n)
      · have hg := hMob.2.2 n hn1 hsq
        change g n = _ at hg
        dsimp [Z, E, F, affineNat] at hs hsq ⊢
        simp only [one_div] at hs ⊢
        simp [hs, hsq, not_lt_of_ge hs, hg]
      · have hmu := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        dsimp [Z, E, F, affineNat] at hs hsq hmu ⊢
        simp only [one_div] at hs ⊢
        simp [hs, hsq, hmu]
    · have hlt := lt_of_not_ge hs
      dsimp [Z, E, F, affineNat] at hs hlt ⊢
      simp only [one_div] at hs hlt ⊢
      simp [hs, hlt]
  have hcover : B ⊆ smoothBad M Z E ∪ roughBad M Z := by
    intro n hn
    obtain ⟨hnI, hbad⟩ := mem_filter.mp hn
    rcases hbad with hs | hr
    · exact mem_union_left _ (mem_filter.mpr ⟨hI hnI, hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hI hnI, hr⟩)
  have hcard : B.card ≤ (smoothBad M Z E).card + (roughBad M Z).card :=
    (card_le_card hcover).trans (card_union_le _ _)
  have hF : ∀ n ∈ B, ‖F n‖ ≤ ((affineNat fa ν n).divisors.card : ℝ) := by
    intro n hn
    exact hFb X ξ γ hdis hξ hγ (affineNat fa ν n) (hpos n (mem_filter.mp hn).1)
  have hcs := cauchy_unit_weight I B F g
    (fun n => ((affineNat fa ν n).divisors.card : ℝ)) (filter_subset _ _)
    (fun _ _ => Nat.cast_nonneg _) hF (fun n _ => hMob.1 n)
  rw [heq]
  exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (sum_nonneg (fun n _ => sq_nonneg _)))


end ReduceCore958
