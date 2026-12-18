import Mathlib

noncomputable section

namespace MertensV3

/-- Logarithmically weighted primes, with the upper endpoint included. -/
def primeLogSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)

/-- Logarithmically weighted prime powers, using Mathlib's von Mangoldt function. -/
def primePowerLogSum (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)

/-- Closed normalization and edge pins. These are conclusions, never assumptions. -/
def CorePins : Prop :=
  (∀ x : ℝ, primeLogSum x =
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) ∧
  (∀ x : ℝ, primePowerLogSum x =
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)) ∧
  Real.log (0 : ℝ) = 0 ∧
  Real.log (1 : ℝ) = 0 ∧
  (1 : ℝ) / 0 = 0 ∧
  ⌊(0 : ℝ)⌋₊ = 0 ∧
  ⌊(1 : ℝ)⌋₊ = 1 ∧
  (∀ x : ℝ, x ≤ 0 → ⌊x⌋₊ = 0) ∧
  (∀ x : ℝ, x < 2 → primeLogSum x = 0 ∧ primePowerLogSum x = 0) ∧
  ArithmeticFunction.vonMangoldt 0 = 0 ∧
  ArithmeticFunction.vonMangoldt 1 = 0 ∧
  ArithmeticFunction.vonMangoldt 2 = Real.log 2 ∧
  ArithmeticFunction.vonMangoldt 4 = Real.log 2 ∧
  ArithmeticFunction.vonMangoldt 6 = 0 ∧
  primeLogSum 2 = Real.log 2 / 2 ∧
  primePowerLogSum 2 = Real.log 2 / 2 ∧
  primeLogSum 4 = Real.log 2 / 2 + Real.log 3 / 3 ∧
  primePowerLogSum 4 = 3 * Real.log 2 / 4 + Real.log 3 / 3 ∧
  Real.log (Nat.factorial 0 : ℝ) = 0 ∧
  Real.log (Nat.factorial 0 : ℝ) / (0 : ℝ) = 0

end MertensV3
