import RCRuDefs

namespace RootcountCPlan
open scoped BigOperators

def CRTReduction : Prop := ∀ u S : ℕ, 1 ≤ u → Squarefree S →
  ∀ [NeZero (u * Nat.gcd u S)], ∀ c0 v0 d0 : ℤ,
  Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 → ∃ γ : ℤ,
    Int.ModEq (u * Nat.gcd u S) (γ*(S / Nat.gcd u S : ℕ)) 1 ∧
    ∀ h k : ℤ, ‖ruExp u S c0 v0 d0 h k‖ ≤
      (Nat.gcd u S : ℝ)⁻¹ * ∑ j ∈ Finset.range (Nat.gcd u S),
        ‖Kl (u * Nat.gcd u S) (γ*h+(j : ℤ)*u) (γ*k*((u : ℤ)*d0-1))‖

end RootcountCPlan
