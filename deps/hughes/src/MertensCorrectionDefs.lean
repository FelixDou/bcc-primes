import MertensCoreDefs

noncomputable section

namespace MertensV3

/-- The convergent correction in the prime-only Legendre proof. -/
def primeCorrection (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n,
    Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))

def CorrectionPins : Prop :=
  CorePins ∧
  (∀ n : ℕ, primeCorrection n =
    ∑ p ∈ Nat.primesLE n,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ∧
  primeCorrection 0 = 0 ∧
  primeCorrection 1 = 0 ∧
  primeCorrection 2 = Real.log 2 / 2 ∧
  primeCorrection 4 = Real.log 2 / 2 + Real.log 3 / 6 ∧
  (∀ n : ℕ, ∀ p ∈ Nat.primesLE n,
    0 < (p : ℝ) * ((p : ℝ) - 1))

end MertensV3
