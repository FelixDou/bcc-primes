import TypeIPieces972

/-! The four remaining assembly obligations, each a proper subexpression of the Type I sum.
No statement here assumes TypeITerm or its conclusion. No proof is claimed. -/
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL CofTypeI959 CofTypeICoarse959
namespace CofTypeIAssembly972

/-- Exact finite regrouping. The tuple coprimality premise is needed only for class transport. -/
def Regroup : Prop :=
  Coefficients → ResidueClasses → AffineProgression → ClassSplit →
  ∀ (X : Data) (ξ γ g : ℕ → ℂ) (x κ A : ℝ) (fa : ℕ) (ν : ℤ),
    1 ≤ x → 0 < A → 1 ≤ fa → ν ≠ 0 →
    1 ≤ (fa : ℤ) * (⌊x⌋₊ + 1) + ν →
    (∀ n, ‖g n‖ ≤ 1) →
    (∀ a : Tup X, Nat.Coprime (TypeI.av a) (badModulus fa ν)) →
    CofPlan.Sfa X ξ γ fa ν x (truncated x κ g) =
      classLeft X (sig ξ) γ g x κ A fa ν + largePart X (sig ξ) γ g x κ A fa ν

/-- The TypeIBody error, summed with the coarse class loss. The choice b precedes ν.
The separate classMain term is retained, so this statement does not assert decay of it. -/
def ClassError : Prop :=
  Coefficients → ClassLoss → TypeI.TypeIBody →
  ∀ (K0 : ℕ) (θ κ A : ℝ) (fa : ℕ) (v1 : ℝ),
    1 ≤ K0 → 0 < θ → θ < 1 → 0 < A → 1 ≤ fa →
    ∃ b : ℝ, 0 < b ∧ ∀ Cflat : ℝ, 1 ≤ Cflat → 10 * b ≤ Cflat →
      ∀ ν : ℤ, ν ≠ 0 → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ g : ℕ → ℂ),
          TypeI.Bands X x θ (Real.log x ^ Cflat) →
          (∀ i : Fin X.K, Vb X i ≤ v1) →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
          ‖classLeft X ξ γ g x κ A fa ν - classMain X ξ γ g x κ A b fa ν‖ ≤
            C * x * Real.log x ^ (-A)

/-- The class main term: use RoughABody after the exact Vr and pair identities.
The conductor exponent b is any fixed positive real. No bound on TLeft is a premise. -/
def ClassMain : Prop :=
  ClassLoss → VrFactor → PairIdentity → PairCorrectionBound → SmoothFactorBound →
  MainBound → TypeI.ApBody → Rough.RoughABody →
  ∀ (K0 : ℕ) (θ κ A b : ℝ) (fa : ℕ) (v1 : ℝ),
    1 ≤ K0 → 0 < θ → θ < 1 → 0 < κ → κ < 1 → 0 < A → 0 < b → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ g : ℕ → ℂ),
          TypeI.Bands X x θ (Real.log x ^ Cflat) →
          (∀ i : Fin X.K, Vb X i ≤ v1) →
          (badModulus fa ν : ℝ) ≤ Real.log x ^ Cflat →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
          ‖classMain X ξ γ g x κ A b fa ν‖ ≤ C * x * Real.log x ^ (-A)

/-- The large fixed-prime part, using ApBody at modulus fa*y and the reciprocal tail. -/
def LargeTail : Prop :=
  Coefficients → SummatoryTau → FixedPrimeTail → TypeI.ApBody →
  ∀ (K0 : ℕ) (θ κ A : ℝ) (fa : ℕ) (v1 : ℝ),
    1 ≤ K0 → 0 < θ → θ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ g : ℕ → ℂ),
          TypeI.Bands X x θ (Real.log x ^ Cflat) →
          (∀ i : Fin X.K, Vb X i ≤ v1) →
          (badModulus fa ν : ℝ) ≤ Real.log x ^ Cflat →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
          ‖largePart X ξ γ g x κ A fa ν‖ ≤ C * x * Real.log x ^ (-A)

end CofTypeIAssembly972
