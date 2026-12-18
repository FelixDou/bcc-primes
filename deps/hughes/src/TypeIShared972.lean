import CofPlan
import CofBridgeDefs

/-! Shared Type I split definitions. No original frozen definition is restated. -/
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL
namespace CofTypeI959

def smooth (Z : ℝ) (n : ℕ) : Prop := 1 ≤ n ∧ sPart Z n = n

noncomputable def H (Z E : ℝ) (g : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ s ∈ t.divisors,
    if smooth Z s ∧ (s : ℝ) ≤ E ∧ smooth Z (t / s) ∧ (t / s : ℕ) ≤ E then
      g s * (CofPlan.mu (t / s) : ℂ) else 0

noncomputable def J (x κ : ℝ) (v : ℕ) : ℂ :=
  (CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ) v : ℂ)

noncomputable def W (x κ : ℝ) (g : ℕ → ℂ) (y : ℕ) : ℂ :=
  if y = 0 then 0 else
    H (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) g (sPart (Rough.Zc x κ) y) *
      J x κ (rPart (Rough.Zc x κ) y)

noncomputable def truncated (x κ : ℝ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ y ∈ n.divisors, W x κ g y

noncomputable def badPart (B y : ℕ) : ℕ :=
  ∏ p ∈ B.primeFactors, p ^ y.factorization p

def supportedOn (B y : ℕ) : Prop := 1 ≤ y ∧ ∀ p ∈ y.primeFactors, p ∣ B

noncomputable def normW (x κ : ℝ) (g : ℕ → ℂ) (B y0 z : ℕ) : ℂ :=
  if 1 ≤ z ∧ Nat.Coprime z B then W x κ g (y0 * z) / (TypeI.tau 4 y0 : ℂ) else 0

noncomputable def classXi (m c : ℕ) (ξ : ℕ → ℂ) (a : ℕ) : ℂ :=
  if (a : ℤ) ≡ c [ZMOD (m : ℤ)] then ξ a else 0

noncomputable def classGamma (m c : ℕ) (ν : ℤ) (γ : ℕ → ℂ) (h : ℕ) : ℂ :=
  if (c : ℤ) * h ≡ ν [ZMOD (m : ℤ)] then γ h else 0

noncomputable def smoothFactor (x κ : ℝ) (g : ℕ → ℂ) (B y0 r N : ℕ) : ℂ :=
  (∑ t ∈ Icc 1 ⌊x ^ (1 / 50 : ℝ)⌋₊,
    if smooth (Rough.Zc x κ) t ∧ Nat.Coprime t (B * N) ∧ r ∣ t then
      H (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) g (y0 * t) / (t.totient : ℂ) else 0) /
    (TypeI.tau 4 y0 : ℂ)

noncomputable def pairSum (x κ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊,
    ∑ e ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊,
      if Nat.Coprime (d * e) N then
        CofPlan.aU x κ d * CofPlan.aU x κ e / ((d * e).totient : ℝ) else 0

noncomputable def pairCorrection (x κ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊,
    ∑ e ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊,
      if Nat.Coprime (d * e) N then
        CofPlan.aU x κ d * CofPlan.aU x κ e /
            ((d.totient : ℝ) * e.totient) *
          ((d.gcd e).totient / (d.gcd e : ℝ) - 1) else 0


end CofTypeI959

namespace CofTypeIAssembly972
open CofTypeI959

noncomputable def cutoff (x : ℝ) : ℕ := ⌊x ^ (9 / 20 : ℝ)⌋₊
noncomputable def classCutoff (x A : ℝ) : ℝ := Real.log x ^ (2 * A + 10)
noncomputable def lower (x : ℝ) (fa : ℕ) (ν : ℤ) : ℕ :=
  ((fa : ℤ) * (⌊x⌋₊ + 1) + ν).toNat
noncomputable def upper (x : ℝ) (fa : ℕ) (ν : ℤ) : ℕ :=
  ((fa : ℤ) * ⌊2 * x⌋₊ + ν).toNat
noncomputable def badModulus (fa : ℕ) (ν : ℤ) : ℕ := fa * ν.natAbs
noncomputable def smallParts (x A : ℝ) (fa : ℕ) (ν : ℤ) : Finset ℕ :=
  (Icc 1 ⌊classCutoff x A⌋₊).filter (supportedOn (badModulus fa ν))
noncomputable def units (fa y0 : ℕ) : Finset ℕ :=
  (range (fa * y0)).filter (fun c => Nat.Coprime c (fa * y0))

/-- Raw tuple coefficient ξ: callers of Sfa supply sig ξ here. -/
noncomputable def classLeft (X : Data) (ξ γ g : ℕ → ℂ) (x κ A : ℝ)
    (fa : ℕ) (ν : ℤ) : ℂ :=
  ∑ y0 ∈ smallParts x A fa ν, (TypeI.tau 4 y0 : ℂ) *
    ∑ c ∈ units fa y0,
      TypeI.TLeft X (cutoff x) (normW x κ g (badModulus fa ν) y0) ν
        (classXi (fa * y0) c ξ) (classGamma (fa * y0) c ν γ)
        (lower x fa ν) (upper x fa ν)

noncomputable def classMain (X : Data) (ξ γ g : ℕ → ℂ) (x κ A b : ℝ)
    (fa : ℕ) (ν : ℤ) : ℂ :=
  ∑ y0 ∈ smallParts x A fa ν, (TypeI.tau 4 y0 : ℂ) *
    ∑ c ∈ units fa y0,
      TypeI.TMain X (cutoff x) (normW x κ g (badModulus fa ν) y0) ν
        (classXi (fa * y0) c ξ) (classGamma (fa * y0) c ν γ)
        (lower x fa ν) (upper x fa ν) (Real.log x ^ b)

noncomputable def largePart (X : Data) (ξ γ g : ℕ → ℂ) (x κ A : ℝ)
    (fa : ℕ) (ν : ℤ) : ℂ :=
  ∑ y ∈ (Icc 1 (cutoff x)).filter
      (fun y => classCutoff x A < (badPart (badModulus fa ν) y : ℝ)),
    W x κ g y * ∑ N ∈ (Icc (lower x fa ν) (upper x fa ν)).filter
      (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((fa * y : ℕ) : ℤ)]), TypeI.Fb X ξ γ N

end CofTypeIAssembly972

namespace CofTypeIShared972
/-- Observable values pin the boundary conventions and the real pair normalization. -/
def Pins : Prop :=
  CofTypeI959.smooth 1 1 ∧ ¬ CofTypeI959.smooth 1 0 ∧
  (∀ g : ℕ → ℂ, CofTypeI959.W 1 0 g 0 = 0) ∧
  (∀ g : ℕ → ℂ, CofTypeI959.truncated 1 0 g 0 = 0) ∧
  CofTypeI959.pairSum 1 0 1 = 1 ∧ CofTypeI959.pairCorrection 1 0 1 = 0 ∧
  CofTypeIAssembly972.cutoff 1 = 1 ∧
  CofTypeIAssembly972.lower 1 1 (-1) = 1 ∧
  CofTypeIAssembly972.upper 1 1 (-1) = 1 ∧
  CofTypeIAssembly972.badModulus 2 (-3) = 6 ∧
  CofTypeI959.supportedOn 1 1 ∧ ¬ CofTypeI959.supportedOn 1 2
end CofTypeIShared972
