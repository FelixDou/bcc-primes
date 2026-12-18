import TypeIShared972

/-! OPEN interfaces only. No proof or axiom is included. -/
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL
namespace CofTypeI959

/-- A reusable moment interface already established locally in n68, to freeze separately. -/
def SummatoryTau : Prop :=
  ∀ k M : ℕ, (∑ n ∈ Ioc 0 M, (TypeI.tau (k + 1) n : ℝ)) ≤
    (M : ℝ) * (1 + Real.log M) ^ k

/-- Exact pointwise higher moments, including n=0, and their unshifted finite sums. -/
def HigherMoments : Prop :=
  (∀ n : ℕ, TypeI.tau 3 n ^ 4 ≤ TypeI.tau 81 n) ∧
  (∀ n : ℕ, n.divisors.card ^ 4 ≤ TypeI.tau 16 n) ∧
  (SummatoryTau → ∀ M : ℕ,
    (∑ n ∈ Ioc 0 M, (TypeI.tau 3 n : ℝ) ^ 4) ≤ (M : ℝ) * (1 + Real.log M) ^ 80 ∧
    (∑ n ∈ Ioc 0 M, (n.divisors.card : ℝ) ^ 4) ≤ (M : ℝ) * (1 + Real.log M) ^ 15)

/-- Exact finite coefficient object and the sharper tau_2 bound. -/
def Coefficients : Prop :=
  ∀ (x κ : ℝ) (g : ℕ → ℂ), 1 ≤ x → (∀ n, ‖g n‖ ≤ 1) →
    (∀ y, ‖W x κ g y‖ ≤ (y.divisors.card : ℝ)) ∧
    (∀ y, W x κ g y ≠ 0 → 1 ≤ y ∧ (y : ℝ) ≤ x ^ (21 / 50 : ℝ)) ∧
    (∀ n, 1 ≤ n →
      (sPart (Rough.Zc x κ) n : ℝ) ≤ x ^ (1 / 100 : ℝ) →
      CofPlan.c2 x κ g n = truncated x κ g n) ∧
    (∀ n, 1 ≤ n → ‖truncated x κ g n‖ ≤ (TypeI.tau 3 n : ℝ))

/-- Weighted e-truncation; a separate theorem, not a new assumption of TypeITerm. -/
def Truncation : Prop :=
  CofPlan.PrimeBounds → CofPlan.FbTau → SummatoryTau → HigherMoments → Coefficients →
  ∀ (κ A : ℝ) (fa : ℕ) (ν : ℤ), 0 < κ → κ < 1 → 0 < A → 1 ≤ fa →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (ξ γ g : ℕ → ℂ),
        (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) →
        (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
        ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c2 x κ g) -
          CofPlan.Sfa X ξ γ fa ν x (truncated x κ g)‖ ≤ C * x * Real.log x ^ (-A)

/-- Exact tuple-class restriction, including modulus one and nonunit nu. -/
def ResidueClasses : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ) (m N : ℕ) (ν : ℤ), 1 ≤ m →
    (∀ a : Tup X, Nat.Coprime (TypeI.av a) m) →
    (∑ c ∈ (range m).filter (fun c => Nat.Coprime c m),
      TypeI.Fb X (classXi m c ξ) (classGamma m c ν γ) N) =
        if (N : ℤ) ≡ ν [ZMOD (m : ℤ)] then TypeI.Fb X ξ γ N else 0

/-- Finite affine progression change of variables with the actual positive endpoints. -/
def AffineProgression : Prop :=
  ∀ (F : ℕ → ℂ) (fa y : ℕ) (ν : ℤ) (l h : ℕ), 1 ≤ fa → 1 ≤ y →
    1 ≤ (fa : ℤ) * (l + 1) + ν →
    (∑ n ∈ (Ioc l h).filter (fun n => y ∣ n), F (((fa : ℤ) * n + ν).toNat)) =
      ∑ N ∈ (Icc (((fa : ℤ) * (l + 1) + ν).toNat) (((fa : ℤ) * h + ν).toNat)).filter
        (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa * y : ℕ) : ℤ)]), F N

/-- Split into bad-prime part, retaining the gcd indicator and normalization. -/
def ClassSplit : Prop :=
  ResidueClasses → ∀ (X : Data) (ξ γ g : ℕ → ℂ) (x κ : ℝ)
    (fa B y0 Q lo hi : ℕ) (ν : ℤ),
    1 ≤ fa → 1 ≤ B → fa ∣ B → supportedOn B y0 →
    (∀ a : Tup X, Nat.Coprime (TypeI.av a) B) →
    (∑ z ∈ (Icc 1 Q).filter (fun z => Nat.Coprime z B), W x κ g (y0 * z) *
      ∑ N ∈ (Icc lo hi).filter
        (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa * y0 * z : ℕ) : ℤ)]), TypeI.Fb X ξ γ N) =
      (TypeI.tau 4 y0 : ℂ) *
        ∑ c ∈ (range (fa * y0)).filter (fun c => Nat.Coprime c (fa * y0)),
          TypeI.TLeft X Q (normW x κ g B y0) ν
            (classXi (fa * y0) c ξ) (classGamma (fa * y0) c ν γ) lo hi

/-- The difficult exact reindexing; Q support is imposed on the complete coefficient. -/
def VrFactor : Prop :=
  ∀ (x κ : ℝ) (g : ℕ → ℂ) (B y0 r N : ℕ), 1 ≤ x →
    1 ≤ B → (B : ℝ) ≤ Rough.Zc x κ → supportedOn B y0 →
    1 ≤ r → (r : ℝ) ≤ Rough.Zc x κ →
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (normW x κ g B y0) r N =
      smoothFactor x κ g B y0 r N * (pairSum x κ N : ℂ)

/-- Exact signed correction identity, for all real cutoffs including negative ones. -/
def PairIdentity : Prop :=
  ∀ (x κ : ℝ) (N : ℕ),
    pairSum x κ N = Rough.Dsum x κ N ^ 2 + pairCorrection x κ N

/-- Common-prime correction estimate; the n108 reviewed range is retained. -/
def PairCorrectionBound : Prop :=
  ∃ C : ℝ, ∀ (x κ : ℝ) (N : ℕ), 1 ≤ x → 2 ≤ Rough.Zc x κ →
    |pairCorrection x κ N| ≤ C * (1 + Real.log x) ^ 2 / Rough.Zc x κ

/-- Uniform smooth-factor bound, with the original unit-disc hypothesis. -/
def SmoothFactorBound : Prop :=
  ∃ C : ℝ, ∀ (x κ : ℝ) (g : ℕ → ℂ) (B y0 r N : ℕ),
    1 ≤ x → 1 ≤ y0 → (∀ n, ‖g n‖ ≤ 1) →
    ‖smoothFactor x κ g B y0 r N‖ ≤ C * (1 + Real.log x) ^ 2

/-- No hard-coded or unproved character-cardinality hypothesis in the consumer. -/
def MainBound : Prop :=
  ∀ (X : Data) (Q lo hi : ℕ) (W ξ γ : ℕ → ℂ) (ν : ℤ) (R V F : ℝ),
    1 ≤ R → 0 ≤ V → 0 ≤ F →
    (∀ r ∈ Icc 1 ⌊R⌋₊, ∀ N ∈ Icc lo hi, ‖TypeI.Vr Q W r N‖ ≤ V) →
    (∑ N ∈ Icc lo hi, ‖TypeI.Fb X ξ γ N‖) ≤ F →
    ‖TypeI.TMain X Q W ν ξ γ lo hi R‖ ≤ R ^ 2 * F * V

end CofTypeI959

namespace CofTypeITrunc959
def HolderFourth : Prop :=
  ∀ (S T : Finset ℕ) (a b : ℕ → ℝ), T ⊆ S →
    (∑ n ∈ T, a n * b n) ^ 4 ≤ (T.card : ℝ) ^ 2 *
      (∑ n ∈ S, a n ^ 4) * (∑ n ∈ S, b n ^ 4)

def FiniteError : Prop :=
  CofTypeI959.Coefficients → CofPlan.FbTau → HolderFourth →
  ∀ (X : Data) (ξ γ g : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ), 1 ≤ x →
    (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) →
    (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
    (∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 1 ≤ ((fa : ℤ) * n + ν).toNat) →
    ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c2 x κ g) -
      CofPlan.Sfa X ξ γ fa ν x (CofTypeI959.truncated x κ g)‖ ^ 4 ≤
      (((Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n => x ^ (1 / 100 : ℝ) < (ArcsAL.sPart (Rough.Zc x κ) n : ℝ))).card : ℝ) ^ 2 *
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (TypeI.tau 3 n : ℝ) ^ 4) *
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((((fa : ℤ) * n + ν).toNat).divisors.card : ℝ)) ^ 4)
end CofTypeITrunc959

namespace CofTypeICoarse959
/-- Replacement for the specialized small fixed-prime class count. -/
def ClassLoss : Prop :=
  ∀ (fa : ℕ) (A L : ℝ), 0 < A → 1 ≤ L →
    (∑ y ∈ Icc 1 ⌊L ^ (2 * A + 10)⌋₊, (TypeI.tau 4 y : ℝ) * (fa * y).totient) ≤
      (fa : ℝ) * (2 * A + 11) ^ 3 * L ^ (4 * A + 23)

/-- Only the tail half of the initial FixedPrimeBounds interface is needed. -/
def FixedPrimeTail : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ C : ℝ, ∀ Y T : ℝ, 1 ≤ Y →
    ∑ y ∈ (Icc 1 ⌊T⌋₊).filter (fun y => CofTypeI959.supportedOn B y ∧ Y < (y : ℝ)),
      (TypeI.tau 4 y : ℝ) / y ≤ C * Y ^ (-(1 / 2 : ℝ))

end CofTypeICoarse959
