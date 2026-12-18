import RCRuDefs

namespace RootcountCPlan
open scoped BigOperators

def FullRuBounds : Prop := ∃ CK : ℝ, 0 ≤ CK ∧
  ∀ u S : ℕ, 1 ≤ u → Squarefree S → ∀ c0 v0 d0 : ℤ,
  Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 →
  (∀ h k : ℤ, k ≠ 0 → ‖ruExp u S c0 v0 d0 h k‖ ≤
    CK*((u * Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)*
      (Nat.gcd k.natAbs (u * Nat.gcd u S) : ℝ)^(1/4 : ℝ)) ∧
  (∀ h : ℤ, h ≠ 0 → ‖ruExp u S c0 v0 d0 h 0‖ ≤
    CK*((u * Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)*
      ((Nat.gcd u S * Nat.gcd h.natAbs u : ℕ) : ℝ)^(1/4 : ℝ))

end RootcountCPlan
