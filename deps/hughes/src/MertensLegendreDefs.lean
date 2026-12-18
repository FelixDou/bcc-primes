import MertensCorrectionDefs

namespace MertensV3

/-- Prime-only factorial sandwich, avoiding a prime-power-removal integral. -/
def LegendreComparison : Prop :=
  CorrectionPins ∧ ∀ n : ℕ,
    (n : ℝ) * primeLogSum (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) * primeLogSum (n : ℝ) + (n : ℝ) * primeCorrection n

end MertensV3
