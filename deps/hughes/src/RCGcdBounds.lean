import RootcountDefs

namespace RootcountCPlan
open scoped BigOperators

def GcdBounds : Prop := ∀ u s : ℕ, 1 ≤ u → 1 ≤ s → ∀ γ q h k j : ℤ,
  Int.gcd γ (u*s : ℕ) = 1 → Int.gcd q (u*s : ℕ) = 1 →
  Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) ≤
    if k = 0 then s*Nat.gcd h.natAbs u else Nat.gcd k.natAbs (u*s)

end RootcountCPlan
