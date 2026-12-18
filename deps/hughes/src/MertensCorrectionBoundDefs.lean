import MertensCorrectionDefs

namespace MertensV3

/-- A telescoping comparison with all integers gives the uniform bound 2. -/
def CorrectionBound : Prop :=
  CorrectionPins ∧ ∀ n : ℕ,
    0 ≤ primeCorrection n ∧ primeCorrection n ≤ 2

end MertensV3
