import RCFourierDefs

namespace RootcountCPlan
open scoped BigOperators

def DFTBoxIdentity : Prop := ∀ (m : ℕ) [NeZero m], ∀ M : ℕ,
  ∀ p : Fin M → ZMod m × ZMod m, ∀ s t : Finset (ZMod m),
    (cycCount p s t : ℂ) = ∑ h : ZMod m, ∑ k : ZMod m,
      normalizedDFT (cycIndicator s) h * normalizedDFT (cycIndicator t) k * cycExp p h k

end RootcountCPlan
