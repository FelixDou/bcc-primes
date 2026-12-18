import ModuliPlan

/-!
Minimal correction of the first frozen plan's exact endpoint constant.
For nu>0, y2 can exceed 4*Y0/a arbitrarily far out near phi/2. The safe
constant is 5 once x>=2*|nu|. All shared objects are imported, never redefined.
Only the affected slice facts and sieve/model interfaces are replaced.
-/
namespace ModuliPlanPatch
open ModuliPlan

def SliceFacts (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : Prop :=
  0 < a ∧ 2 ≤ y1 ν h a x ∧
  wLast N κ x ≤ Real.log (y1 ν h a x) ∧
  Real.log (y2 ν h a x) ≤ 2 * wLast N κ x ∧
  Y0 N κ x / (2 * (a : ℝ)) ≤ y1 ν h a x ∧
  y2 ν h a x ≤ 5 * Y0 N κ x / (a : ℝ) ∧
  (ν.natAbs : ℝ) < (a : ℝ) * h ∧
  ∀ p : ℕ, p ∈ lastPrimes ν N κ x h a ↔
    p.Prime ∧ y1 ν h a x < (p : ℝ) ∧ (p : ℝ) ≤ y2 ν h a x

def SieveBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ κ : ℝ, 0 < κ → ∀ (B : ℝ) (N : ℕ),
    ∃ E xs : ℝ, 0 ≤ E ∧ 2 ≤ xs ∧ ∀ x : ℝ, xs ≤ x →
      ∀ h ∈ moduli ν N κ x, ∀ a : Prefix N κ x,
        SliceFacts ν N κ x h (prefixProd N κ x a) ∧
        X ν N κ x h (prefixProd N κ x a) / 2 -
          E * cW B x * y2 ν h (prefixProd N κ x a) x * Real.log x ^ (-2 : ℝ) ≤
        weightedModel ν N B κ x h (prefixProd N κ x a)

def Sieve : Prop := Moduli.APIn → FundLemma.Lower → ModuliPlan.DimensionBody → SieveBody

def Model : Prop :=
  SieveBody → Moduli.DyadicIn → Moduli.BandEst → ModuliPlan.ModelBody

end ModuliPlanPatch
