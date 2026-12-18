import MertensCoreDefs

namespace MertensV3

/-- Only a coarse factorial estimate is needed; full Stirling is unnecessary. -/
def FactorialBounds : Prop :=
  CorePins ∧ ∀ n : ℕ, 1 ≤ n →
    |Real.log (Nat.factorial n : ℝ) / (n : ℝ) - Real.log (n : ℝ)| ≤ 1

end MertensV3
