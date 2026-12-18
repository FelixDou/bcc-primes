import Mathlib

/-!
# Tau2 (the paper lines 894, 947)

For every real `T ≥ 1`: `∑_{1 ≤ n ≤ T} τ(n)^2 ≤ T (1 + log T)^3`, with the explicit constant `C = 1`
(sharp: equality at `T = 1`). Here `τ(n) = (Nat.divisors n).card`, which equals
`ArithmeticFunction.sigma 0 n` by `ArithmeticFunction.sigma_zero_apply`; `Real.log` is the natural log.
-/

namespace Tau2Stmt

/-- Tau2 with `C = 1`, real cutoff `T ≥ 1`. -/
def Tau2 : Prop :=
  ∀ T : ℝ, 1 ≤ T →
    ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T * (1 + Real.log T) ^ 3

end Tau2Stmt
