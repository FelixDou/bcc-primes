import RootRAlgebra494

namespace RootR494
open Reg Count Dirty Engine EngineRoot RootDecomp479
open scoped BigOperators
open MeasureTheory

open Classical in
lemma compare (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T : ℝ) (R : ℕ)
    (Xf : ℝ → ℝ → ℝ → Data) (mass err : ℝ)
    (hAr : momentA X k L A0 ν A B R =
      ((C (setup X) ^ 2 : ℝ) : ℂ) *
        ∑ p ∈ closedPaths X ν T R, pathW X k R p * ((Ncount X k ν A B R p : ℕ) : ℂ))
    (hZero : ∀ p : PathV X R, ¬ Coherent X R p → Ncount X k ν A B R p = 0)
    (hIm : (momentA X k L A0 ν A B R).im = 0)
    (hModel : (∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R) =
      C (setup X) ^ 2 * ∑ p ∈ (closedPaths X ν T R).filter (Coherent X R),
        (pathW X k R p).re * (∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹) *
          (volume (Vset X k ν A B R p)).toReal)
    (herr : ∀ p ∈ closedPaths X ν T R, Coherent X R p →
      |((Ncount X k ν A B R p : ℕ) : ℝ) - mainN X k ν A B R p| ≤ A * B * err)
    (hmass : C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤ mass)
    (hAB : 0 ≤ A * B) (he : 0 ≤ err) :
    ‖momentA X k L A0 ν A B R -
      ((A * B / (Real.pi ^ 2 / 6) *
        ∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R : ℝ) : ℂ)‖ ≤ A * B * (mass * err) := by
  classical
  let s := (closedPaths X ν T R).filter (Coherent X R)
  have hRe : (momentA X k L A0 ν A B R).re =
      C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R,
        (pathW X k R p).re * (Ncount X k ν A B R p : ℝ) := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
      Complex.natCast_im, mul_zero, zero_mul, sub_zero, Complex.re_sum] using congrArg Complex.re hAr
  have hFilter : (∑ p ∈ s, (pathW X k R p).re * (Ncount X k ν A B R p : ℝ)) =
      ∑ p ∈ closedPaths X ν T R, (pathW X k R p).re * (Ncount X k ν A B R p : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hps
    have hnc : ¬ Coherent X R p := by
      intro hc
      exact hps (Finset.mem_filter.mpr ⟨hp, hc⟩)
    simp [hZero p hnc]
  have hMain : A * B / (Real.pi ^ 2 / 6) *
      (∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R) =
        C (setup X) ^ 2 * ∑ p ∈ s, (pathW X k R p).re * mainN X k ν A B R p := by
    rw [hModel]
    calc
      _ = C (setup X) ^ 2 *
          (A * B / (Real.pi ^ 2 / 6) *
            ∑ p ∈ s, (pathW X k R p).re *
              (∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹) *
              (volume (Vset X k ν A B R p)).toReal) := by dsimp [s]; ring
      _ = _ := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        unfold mainN
        ring
  rw [hMain]
  apply scalar_error s (pathW X k R) (fun p => (Ncount X k ν A B R p : ℝ))
    (mainN X k ν A B R) _ (C (setup X) ^ 2) (A * B) err mass
    (sq_nonneg _) hAB he hIm
  · rw [hFilter]
    exact hRe
  · intro p hp
    exact herr p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · apply le_trans _ hmass
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp hps
    exact norm_nonneg _

end RootR494
