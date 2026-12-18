import CofPlan
import MomentComplete951

namespace TauMoment958
open ReduceProbe951 Finset

theorem tauMoment : CofPlan.TauMoment := by
  intro fa ν hfa
  obtain ⟨C, x0, _, _, h⟩ := affine_second_moment fa hfa ν
  refine ⟨C, x0, fun x hx => ?_⟩
  have hsub : Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ⊆ Icc 1 ⌊2 * x⌋₊ := by
    intro n hn
    have hn' := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, hn'.2⟩
  have hsum : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((affineNat fa ν n).divisors.card : ℝ) ^ 2) ≤
      C * x * Real.log x ^ (3 : ℕ) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)).trans (h x hx)
  simpa only [affineNat, Real.rpow_ofNat] using hsum

end TauMoment958
