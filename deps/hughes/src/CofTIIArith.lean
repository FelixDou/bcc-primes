import CofTIIDefs

/-!
# CofTIIArith: exact coefficient pieces of the split of `CofPlan.TypeIITerm`

Imports the frozen `CofTIIDefs` by name. Closed `Prop`s only; no proofs. Names follow n104's table F1;
`CoefSupport` is new (the support facts that L15 needs for the compressed coefficients).
`Z = Rough.Zc x κ`, `U = x^(1/5)`, `E = x^(1/100)`. L01 and L02 of n104 are not frozen. L02 is the closed pin
`CofPins.SRUnique` (n92) with its hypotheses restated through `CofPins.SRRough` (n90). L01's conjuncts are
`CofPins.SRPart` (n62, `s r = n`), `CofPins.RZRough` (n93, `R_Z(r) = 1`) and three one-line consequences of the pins
(`s, r ≥ 1`; `s(s(n)) = s(n)` by SRUnique with `b = 1`; divisors of `r(n)` are rough by SRRough), which the proofs
of the pieces that need them derive from the pins.
-/

namespace CofTII

open Dirty EngineEnd ArcsAL Finset

/-- L03. A smooth multiplier: if `sPart Z fa = fa` then `s(fa n) = fa s(n)` and `r(fa n) = r(n)`. -/
def SmoothMultiplier : Prop :=
  ∀ (Z : ℝ) (fa n : ℕ), 1 ≤ fa → 1 ≤ n → sPart Z fa = fa →
    sPart Z (fa * n) = fa * sPart Z n ∧ rPart Z (fa * n) = rPart Z n

/-- L04. The factorisation sum `∑_{m = fa s d, s smooth, s ≤ E} g0(s) bU(d)` is `Acf x κ (Gs x fa g0) m`. -/
def FactorCompression : Prop :=
  ∀ (x κ : ℝ) (fa m : ℕ) (g0 : ℕ → ℂ),
    1 ≤ fa → 1 ≤ m → sPart (Rough.Zc x κ) fa = fa →
    (if fa ∣ m then
      ∑ s ∈ (m / fa).divisors,
        if sPart (Rough.Zc x κ) s = s ∧ (s : ℝ) ≤ x ^ (1 / 100 : ℝ)
        then g0 s * ((CofPlan.bU x κ ((m / fa) / s) : ℝ) : ℂ) else 0
     else 0) =
      Acf x κ (Gs x fa g0) m

/-- L05. The divisor cut costs at most `τ(n)^3/H` per `n`. -/
def DivisorTail : Prop :=
  CofPlan.RoughIdentity →
  ∀ (x κ H : ℝ) (g0 : ℕ → ℂ) (n : ℕ),
    0 < H → 1 ≤ n → (∀ s, ‖g0 s‖ ≤ 1) →
    ‖CofPlan.c3 x κ g0 n - c3H x κ H g0 n‖ ≤ ((n.divisors.card : ℕ) : ℝ) ^ 3 / H

/-- L14. The cut coefficient at `n` is the divisor sum over `m ∣ fa n` of `A(m) B(fa n / m)`. -/
def ProductCoefficient : Prop :=
  ∀ (x κ H : ℝ) (fa n : ℕ) (g0 : ℕ → ℂ),
    1 ≤ fa → 1 ≤ n → sPart (Rough.Zc x κ) fa = fa →
    c3H x κ H g0 n =
      ∑ m ∈ (fa * n).divisors, Acf x κ (Gs x fa g0) m * Bcf x κ H (fa * n / m)

/-- New. The supports of the compressed coefficients: `aZ ≠ 0` forces `m > U` and `fa ∣ m`; `bZ ≠ 0`
forces `k > U`. -/
def CoefSupport : Prop :=
  CofPlan.RoughIdentity →
  ∀ (x κ H : ℝ) (fa : ℕ) (g0 : ℕ → ℂ),
    (∀ m : ℤ, aZ x κ (Gs x fa g0) m ≠ 0 → x ^ (1 / 5 : ℝ) < (m : ℝ) ∧ fa ∣ m.toNat) ∧
    (∀ k : ℤ, bZ x κ H k ≠ 0 → x ^ (1 / 5 : ℝ) < (k : ℝ))

/-- L18. For large `x`: `x ≥ e`, `fa ≤ Z` and `fa` is `Z`-smooth. -/
def EventualSmooth : Prop :=
  ∀ (κ : ℝ) (fa : ℕ), κ < 1 → 1 ≤ fa →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      Real.exp 1 ≤ x ∧ (fa : ℝ) ≤ Rough.Zc x κ ∧ sPart (Rough.Zc x κ) fa = fa

end CofTII
