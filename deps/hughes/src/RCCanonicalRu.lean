import RCRuDefs

namespace RootcountCPlan
open scoped BigOperators

def CanonicalRu : Prop := ∀ u S : ℕ, ∀ [NeZero (u*S)], 1 ≤ u → 1 ≤ S →
  ∀ c0 v0 d0 : ℤ,
  (ruPairs u S c0 v0 d0).card = Nat.card (Rootcount.Ru u S c0 v0 d0) ∧
  (ruModPairs u S c0 v0 d0).card = (ruPairs u S c0 v0 d0).card ∧
  ∀ h k : ℤ, ruExp u S c0 v0 d0 h k =
    ∑ q ∈ ruModPairs u S c0 v0 d0,
      ZMod.stdAddChar ((h : ZMod (u*S))*q.1 + (k : ZMod (u*S))*q.2)

end RootcountCPlan
