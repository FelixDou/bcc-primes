import RCRuDefs

namespace RootcountCPlan
open scoped BigOperators

def RuBridge : Prop := ∀ u S : ℕ, ∀ c0 v0 d0 : ℤ,
  (ruPairs u S c0 v0 d0 : Set (ℤ × ℤ)) = Rootcount.Ru u S c0 v0 d0

end RootcountCPlan
