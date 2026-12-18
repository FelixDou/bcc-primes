import MuRateLimit932
import RoughPins

open Finset Filter
namespace MuOverN932

/-- The two rates, with exactly the Cauchy, zero-limit, and VP-adapter premises. -/
theorem main (hc : RoughPlan.MuCauchy) (h0 : RoughPlan.MuSum0)
    (hv : RoughPins.VPtoPNT) : RoughPlan.MuOverN := by
  constructor
  · intro hp
    obtain ⟨c, C, hcpos, hbound⟩ := hc.1 hp
    refine ⟨c, C, hcpos, fun t ht => ?_⟩
    have hlim := h0 (hv hp)
    have hb := MuRateLimit932.limit_bound _ _ (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
      (C * Real.exp (-c * Real.sqrt (Real.log t))) hlim ?_
    · simpa only [sub_zero] using hb
    · filter_upwards [MuRateLimit932.eventually_cast_ge t] with K hK
      simpa only [Nat.floor_natCast] using (hbound t K ht hK).1
  · intro hp A hA
    obtain ⟨C, hbound⟩ := hc.2 hp A hA
    refine ⟨C, fun t ht => ?_⟩
    have hb := MuRateLimit932.limit_bound _ _ (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) (C * Real.log t ^ (-A)) (h0 hp) ?_
    · simpa only [sub_zero] using hb
    · filter_upwards [MuRateLimit932.eventually_cast_ge t] with K hK
      simpa only [Nat.floor_natCast] using (hbound t K ht hK).1

end MuOverN932
