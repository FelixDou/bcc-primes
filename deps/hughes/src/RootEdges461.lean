import RootTargets461

namespace EngineRoot
open Reg Count Dirty Engine MeasureTheory

/-- Totalized integrals, powers, logarithms and the excluded R=0 edge. -/
def AnalyticEdgePins461 : Prop :=
  (∀ f : ℝ × ℝ × ℝ → ℝ, ¬ IntegrableOn f rootBox → (∫ p in rootBox, f p) = 0) ∧
  (0 : ℝ) ^ (1 / 6 : ℝ) = 0 ∧
  (0 : ℝ) ^ (-(1 / 4000 : ℝ)) = 0 ∧
  (∀ x : ℝ, x < 0 →
    x ^ (1 / 6 : ℝ) = Real.exp (Real.log x * (1 / 6 : ℝ)) * Real.cos ((1 / 6 : ℝ) * Real.pi) ∧
    x ^ (-(1 / 4000 : ℝ)) =
      Real.exp (Real.log x * (-(1 / 4000 : ℝ))) * Real.cos ((-(1 / 4000 : ℝ)) * Real.pi)) ∧
  (-1 : ℝ) ^ (1 / 6 : ℝ) = Real.cos ((1 / 6 : ℝ) * Real.pi) ∧
  (-1 : ℝ) ^ (-(1 / 4000 : ℝ)) = Real.cos ((-(1 / 4000 : ℝ)) * Real.pi) ∧
  (∀ x : ℝ, Real.log x ≤ 0 ↔ |x| ≤ 1) ∧
  Real.log (0 : ℝ) = 0 ∧ Real.log (1 : ℝ) = 0 ∧ Real.log (-1 : ℝ) = 0 ∧
  (∀ (x a : ℝ), Real.log x ≤ 0 →
    Real.log x ^ a = if Real.log x = 0 then (if a = 0 then 1 else 0)
      else Real.exp (Real.log (Real.log x) * a) * Real.cos (a * Real.pi)) ∧
  (∀ x : ℝ, Real.exp 1 ≤ x →
    0 < x ∧ 0 < Real.log x ∧ 0 < x ^ (1 / 6 : ℝ) ∧ 0 < x ^ (-(1 / 4000 : ℝ))) ∧
  (∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Data) (hX : X.K = K0),
    BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) =
      Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) * (-(1 / 3 : ℝ))) ∧
    0 < BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ))) ∧
  (¬ 1 ≤ (0 : ℕ)) ∧ (∀ n : ℕ, 1 ≤ n → n ≠ 0)

/-- No omission of any admissible list lies in the dyadic window. -/
def NoOmissionWindow461 (X : Data) (k : Kern) : Prop :=
  ∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ,
    IsOmission X G Dd → ¬ (k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0)

/-- Exact required empty-window conclusion. Remains an explicit proof obligation. -/
def EmptyWindow461 : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B L A0 : ℝ) (n : ℕ),
    NoOmissionWindow461 X k → 1 ≤ n →
    momentA X k L A0 ν A B n = 0 ∧
    (∀ (T s t0 r : ℝ) (Xr : Data), IsRootData X ν A B T s t0 r Xr → sumG Xr k n = 0) ∧
    (∀ (T : ℝ) (Xf : ℝ → ℝ → ℝ → Data),
      (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
        IsRootData X ν A B T s t0 r (Xf s t0 r)) →
      IntegrableOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k n) rootBox ∧
      (∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k n) = 0)

/-- Cheap scale control: d0≤0 makes every omission window empty. -/
def EmptyScalePin461 : Prop :=
  ∀ (X : Data) (k : Kern), k.d0 ≤ 0 → NoOmissionWindow461 X k

end EngineRoot
