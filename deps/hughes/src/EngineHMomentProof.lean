import EngineHMomentSpectral
import EngineHMomentMean

namespace Engine
open Matrix
open scoped ComplexOrder

private theorem normSq_nonneg {ι : Type} [Fintype ι] (f : ι → ℂ) :
    0 ≤ Reg.normSq f := Finset.sum_nonneg (fun i _ => sq_nonneg ‖f i‖)

private theorem zero_of_normSq_zero {ι : Type} [Fintype ι]
    (f : ι → ℂ) (hz : Reg.normSq f = 0) : f = 0 := by
  funext i
  have hi : ‖f i‖ ^ 2 ≤ Reg.normSq f :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖f j‖) (Finset.mem_univ i)
  have hi0 : ‖f i‖ ^ 2 = 0 := le_antisymm (hz ▸ hi) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)

private theorem first_moment_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (R : ℕ)
    (hM : M.PosSemidef) (hR : 1 ≤ R) :
    (star f ⬝ᵥ (M *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) := by
  by_cases hz : Reg.normSq f = 0
  · have hf := zero_of_normSq_zero f hz
    simp [hf, Reg.normSq]
    positivity
  · obtain ⟨w, t, hw, ht, hn, hk⟩ := moment_spectral M f hM
    have hpos : 0 < ∑ i, w i := by
      rw [← hn]
      exact lt_of_le_of_ne (normSq_nonneg f) (Ne.symm hz)
    have hk1 : (star f ⬝ᵥ (M *ᵥ f)).re = ∑ i, w i * t i := by
      simpa only [pow_one] using hk 1
    rw [hk1, hk R, hn]
    exact weighted_moment_bound w t hw ht hpos R hR

/-- The exact frozen interpolation statement, including all zero-base conclusions. -/
theorem h_moment : HMoment := by
  intro ι _ _ M f R hM hR
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  refine ⟨first_moment_bound M f R hM hR, normSq_nonneg f,
    (hM.pow R).re_dotProduct_nonneg f, ?_, ?_⟩
  · intro hz
    have hf := zero_of_normSq_zero f hz
    have hq : (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re = 0 := by simp [hf]
    refine ⟨hq, ?_⟩
    by_cases h1 : R = 1
    · subst R
      simp [hz]
    · have hgt : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
      have he : 0 < 1 - 1 / (R : ℝ) := sub_pos.mpr ((div_lt_one hRpos).mpr hgt)
      have he2 : 0 < (1 - 1 / (R : ℝ)) / 2 := by positivity
      rw [hz, ite_eq_right h1]
      exact ⟨Real.zero_rpow (ne_of_gt he), Real.zero_rpow (ne_of_gt he2)⟩
  · intro hq
    rw [hq]
    constructor
    · exact Real.zero_rpow (by positivity)
    · exact Real.zero_rpow (by positivity)

end Engine
