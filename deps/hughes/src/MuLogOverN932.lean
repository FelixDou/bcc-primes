import MuRateLimit932
import RoughPins

open Finset Filter
namespace MuLogOverN932

/-- The two rates for the distance to -1, with no extra analytic premise. -/
theorem main (hc : RoughPlan.MuCauchy) (h1 : RoughPlan.MuLogSum)
    (hv : RoughPins.VPtoPNT) : RoughPlan.MuLogOverN := by
  constructor
  · intro hp
    obtain ⟨c, C, hcpos, hbound⟩ := hc.1 hp
    refine ⟨c, C, hcpos, fun t ht => ?_⟩
    have hlim := h1 (hv hp)
    have hb := MuRateLimit932.limit_bound _ _ (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ))
      (C * Real.exp (-c * Real.sqrt (Real.log t))) hlim ?_
    · simpa only [sub_neg_eq_add] using hb
    · filter_upwards [MuRateLimit932.eventually_cast_ge t] with K hK
      simpa only [Nat.floor_natCast] using (hbound t K ht hK).2
  · intro hp A hA
    obtain ⟨C, hbound⟩ := hc.2 hp A hA
    refine ⟨C, fun t ht => ?_⟩
    have hb := MuRateLimit932.limit_bound _ _ (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) (C * Real.log t ^ (-A)) (h1 hp) ?_
    · simpa only [sub_neg_eq_add] using hb
    · filter_upwards [MuRateLimit932.eventually_cast_ge t] with K hK
      simpa only [Nat.floor_natCast] using (hbound t K ht hK).2

end MuLogOverN932
