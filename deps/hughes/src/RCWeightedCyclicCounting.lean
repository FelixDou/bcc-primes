import RCFourierDefs

namespace RootcountCPlan
open scoped BigOperators

def WeightedCyclicCounting : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ u S : ℕ, ∀ [NeZero (u*S)], 1 ≤ u → 1 ≤ S → ∀ M : ℕ,
  ∀ p : Fin M → ZMod (u*S) × ZMod (u*S), ∀ K : ℝ, 0 ≤ K →
  (∀ h k : ℤ, 0 < max |h| |k| → max |h| |k| ≤ ((u*S/2 : ℕ) : ℤ) →
    ‖cycExp p (h : ZMod (u*S)) (k : ZMod (u*S))‖ ≤ K *
      (if k = 0 then ((Nat.gcd u S * Nat.gcd h.natAbs u : ℕ) : ℝ)^(1/4 : ℝ)
        else (Nat.gcd k.natAbs (u * Nat.gcd u S) : ℝ)^(1/4 : ℝ))) →
  ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
    |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
      (M : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      C*K*(tau3 (u * Nat.gcd u S) : ℝ)*(Nat.gcd u S : ℝ)^(1/4 : ℝ)*
        (2+Real.log ((u*S : ℕ) : ℝ))^2

end RootcountCPlan
