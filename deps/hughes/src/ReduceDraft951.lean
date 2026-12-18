import CofDefs
import MertensV3TransferDefs

noncomputable section
open Finset
namespace ReduceProbe951

def shiftedProduct (Z : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊Z⌋₊, (1 - (p : ℝ) ^ (-1 + 1 / Real.log Z))⁻¹

def ordinaryProduct (Z : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊Z⌋₊, (1 - (p : ℝ)⁻¹)⁻¹

def smoothBad (M : ℕ) (Z E : ℝ) : Finset ℕ :=
  (Icc 1 M).filter (fun n => E < (ArcsAL.sPart Z n : ℝ))

def roughBad (M : ℕ) (Z : ℝ) : Finset ℕ :=
  (Icc 1 M).filter (fun n => ¬ Squarefree (ArcsAL.rPart Z n))

def ShiftedProductUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, Real.exp 4 ≤ Z →
    shiftedProduct Z ≤ C * Real.log Z

def OrdinaryProductUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
    ordinaryProduct Z ≤ C * Real.log Z

/-- Raw Rankin bound: E need not be <= M. The product is positive in this range. -/
def RankinRaw : Prop :=
  ∀ (M : ℕ) (Z E : ℝ), Real.exp 4 ≤ Z → 0 < E →
    ((smoothBad M Z E).card : ℝ) ≤
      (M : ℝ) * E ^ (-(1 / Real.log Z)) * shiftedProduct Z

def SmoothLargeCount : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (Z E : ℝ), Real.exp 4 ≤ Z → 0 < E →
    ((smoothBad M Z E).card : ℝ) ≤
      C * (M : ℝ) * Real.log Z * E ^ (-(1 / Real.log Z))

def RoughNonSquarefreeCount : Prop :=
  ∀ (M : ℕ) (Z : ℝ), 2 ≤ Z →
    ((roughBad M Z).card : ℝ) ≤ 2 * (M : ℝ) / Z

/-- This is an elementary positive-integer moment, with a fixed explicit constant. -/
def TauSecondMoment : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    (∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) ^ 2) ≤
      (M : ℝ) * (1 + Real.log M) ^ 3

/-- Zeros produced by toNat have zero divisor count; no positivity premise is needed here. -/
def AffineTauSecondMoment : Prop :=
  ∀ fa : ℕ, 1 ≤ fa → ∀ ν : ℤ, ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x →
      (∑ n ∈ Icc 1 ⌊2 * x⌋₊,
        ((((fa : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℝ) ^ 2) ≤
          C * x * Real.log x ^ (3 : ℕ)

def FbDivisorBound : Prop :=
  ∀ (X : Dirty.Data) (ξ γ : ℕ → ℂ) (N : ℕ),
    (∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) →
    (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ N →
      ‖TypeI.Fb X ξ γ N‖ ≤ (N.divisors.card : ℝ)

def CauchyExceptional : Prop :=
  ∀ (T S : Finset ℕ) (F : ℕ → ℂ) (a : ℕ → ℝ), S ⊆ T →
    (∀ n ∈ T, 0 ≤ a n) → (∀ n ∈ S, ‖F n‖ ≤ a n) →
      (∑ n ∈ S, ‖F n‖) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ T, (a n) ^ 2

def reducedSum (x κ : ℝ) (fa : ℕ) (ν : ℤ)
    (X : Dirty.Data) (ξ γ g0 : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
    (if (ArcsAL.sPart (Real.exp (Real.log x ^ (1 - κ))) n : ℝ) ≤ x ^ (1 / 100 : ℝ)
     then g0 (ArcsAL.sPart (Real.exp (Real.log x ^ (1 - κ))) n) *
       ((ArithmeticFunction.moebius (ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) n) : ℤ) : ℂ)
     else 0) * TypeI.Fb X ξ γ (((fa : ℤ) * (n : ℤ) + ν).toNat)

def Reduce : Prop :=
  ∀ (κ : ℝ) (fa : ℕ), 0 < κ → κ < 1 / 2 → 1 ≤ fa → ∀ ν : ℤ,
    ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Dirty.Data) (ξ γ g g0 : ℕ → ℂ),
        (∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) →
        (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → Cof.MobType x κ g g0 →
          ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
              g n * TypeI.Fb X ξ γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) -
              reducedSum x κ fa ν X ξ γ g0‖ ≤
            C * x * Real.exp (-(Real.log x ^ κ) / 300)

end ReduceProbe951
