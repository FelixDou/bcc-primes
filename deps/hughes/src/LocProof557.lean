import LocEstimate557

namespace Loc557
open Reg Count Dirty Engine EngineRoot EnginePair EnginePairPlan Matrix
open scoped BigOperators ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_norm (M : Matrix ι ι ℂ) (R : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    ‖(k : ℂ) * ∑ x, ((M * Mᴴ) ^ R) x x‖ =
      k * ∑ x, (((M * Mᴴ) ^ R) x x).re := by
  have hd := (Matrix.posSemidef_self_mul_conjTranspose M).pow R
  have ht : 0 ≤ ∑ x, (((M * Mᴴ) ^ R) x x).re :=
    Finset.sum_nonneg (fun x _ => diag_re_nonneg M R x)
  have he : (∑ x, ((M * Mᴴ) ^ R) x x) =
      ((∑ x, (((M * Mᴴ) ^ R) x x).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [Complex.im_sum, Complex.ofReal_im]
      apply Finset.sum_eq_zero
      intro x _
      exact (Complex.nonneg_iff.mp (hd.diag_nonneg (i := x))).2.symm
  rw [he, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hk ht)]

theorem pair_norm (X : Data) (A B : ℝ)
    (M : Matrix (AState X A B) (AState X A B) ℂ) (f : AState X A B → ℂ) :
    ‖pairStar X M f‖ = C (setup X) ^ 2 * ‖star f ⬝ᵥ (M *ᵥ f)‖ := by
  have he : pairStar X M f =
      ((C (setup X) ^ 2 : ℝ) : ℂ) * star (star f ⬝ᵥ (M *ᵥ f)) := by
    change ((C (setup X) ^ 2 : ℝ) : ℂ) * (f ⬝ᵥ star (M *ᵥ f)) = _
    rw [dotProduct_star, dotProduct_comm (M *ᵥ f) (star f)]
  rw [he, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

theorem rescale (k n t d a q : ℝ) (hk : 0 ≤ k) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    k * (a * n ^ (1 - q) * t ^ q * d ^ q) =
      a * (k * n) ^ (1 - q) * (k * t) ^ q * d ^ q := by
  rw [Real.mul_rpow hk hn, Real.mul_rpow hk ht]
  have hp : k ^ (1 - q) * k ^ q = k := by
    rw [← Real.rpow_add' hk (show 1 - q + q ≠ 0 by ring_nf; norm_num), sub_add_cancel,
      Real.rpow_one]
  calc
    _ = a * (k ^ (1 - q) * k ^ q) * n ^ (1 - q) * t ^ q * d ^ q := by rw [hp]; ring
    _ = _ := by ring

/-- Localized moments-to-pairings, with the frozen hypotheses in gate order. -/
theorem loc (hH : EnginePairPlan.H) (hHol : EnginePairPlan.Hol) : EnginePairPlan.Loc := by
  classical
  intro hE X A B M blk W R S Nb f hR hband hf hNb
  have hraw := raw_estimate hE hHol blk W R M f S Nb hR hband hf hNb
  have hscale := mul_le_mul_of_nonneg_left hraw (sq_nonneg (C (setup X)))
  rw [pair_norm X A B M f, trace_norm M R _ (sq_nonneg _)]
  change C (setup X) ^ 2 * ‖star f ⬝ᵥ (M *ᵥ f)‖ ≤
    Real.sqrt (2 * (W : ℝ) + 1) * (C (setup X) ^ 2 * Reg.normSq f) ^ (1 - 1 / (2 * (R : ℝ))) *
      (C (setup X) ^ 2 * ∑ x, (((M * Mᴴ) ^ R) x x).re) ^ (1 / (2 * (R : ℝ))) *
      (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ)))
  rw [← rescale (C (setup X) ^ 2) (Reg.normSq f)
    (∑ x, (((M * Mᴴ) ^ R) x x).re) (Nb * S ^ 2) (Real.sqrt (2 * (W : ℝ) + 1))
    (1 / (2 * (R : ℝ))) (sq_nonneg _) (ns_nonneg f)
    (Finset.sum_nonneg (fun x _ => diag_re_nonneg M R x))]
  exact hscale

end Loc557
