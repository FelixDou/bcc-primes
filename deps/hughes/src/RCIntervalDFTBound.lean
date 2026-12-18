import RCFourierDefs

namespace RootcountCPlan
open scoped BigOperators

def IntervalDFTBound : Prop := ∀ (m : ℕ) [NeZero m],
  ∀ a : ZMod m, ∀ L : ℕ, L ≤ m →
    normalizedDFT (cycIndicator (cycInterval a L)) 0 = (L : ℂ)/(m : ℂ) ∧
    ∀ h : ZMod m, h ≠ 0 →
      ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤
        min ((L : ℝ)/m) (1/(2*(h.valMinAbs.natAbs : ℝ)))

end RootcountCPlan
