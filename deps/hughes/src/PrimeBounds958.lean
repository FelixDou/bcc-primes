import CofPlan
import OrdinaryProduct951

namespace PrimeBounds958
open ReduceProbe951 Finset

theorem primeBounds (hfirst : MertensV3.First)
    (hpartial : MertensV3.PartialSummation) : CofPlan.PrimeBounds := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, h⟩ := primeHarmonic_upper hfirst hpartial
    refine ⟨C, fun y hy => ?_⟩
    simpa only [primeHarmonic, Nat.primesLE_eq_filter_Icc_one, one_div] using h y (by linarith)
  · obtain ⟨C, _, h⟩ := ordinary_upper_of_pack hfirst hpartial
    refine ⟨C, fun y hy => ?_⟩
    simpa only [ordinaryProduct, Nat.primesLE_eq_filter_Icc_one, one_div] using h y (by linarith)
  · obtain ⟨C, _, h⟩ := shifted_upper_of_pack hfirst hpartial
    refine ⟨C, fun Z hZ => ?_⟩
    simpa only [shiftedProduct, Nat.primesLE_eq_filter_Icc_one] using h Z hZ

end PrimeBounds958
