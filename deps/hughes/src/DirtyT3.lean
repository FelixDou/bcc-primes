import DirtyDefs

/-!
# T3 of Dirty: the raw bounds of lem:dirty (the paper lines 786-808), frozen statements.
Imports `DirtyDefs` by name. `M^raw = Reg.MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B`.
`good` is any predicate that implies the second test (4.15); the paper's `Good X k = Test1 ∧ Test2` is one,
so each bound holds for the paper's raw matrix (see the statement map for why dropping (4.14) is allowed:
`good ⊆ Test2` is all the proof of lines 800-808 uses). Constants: `C₀ = 16 ηm² ψm`,
`C₁ = 16 ηm² ψm max(1, v₀⁻¹)^K`, `ε = B (J+1)^{-K} + B^K f^{-1/4}`.
-/

namespace Dirty

open Reg Count

/-- Raw, `I = ∅` (line 798): every weighted column sum of `M^raw` is `≤ 16 ηm² ψm`. -/
def RawF0 : Prop :=
  ∀ (X : Data) (k : Kern) (ηm ψm : ℝ) (good : State (setup X) → Prop),
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) →
    ∀ (St : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B),
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St ∅ B) t ≤ 16 * ηm ^ 2 * ψm

/-- Raw, `I ≠ ∅` (lines 800-808): every weighted column sum of `M^raw` is `≤ C₁ ε`. -/
def RawF1 : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 ηm ψm : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ s, good s → Test2 X s) →
    ∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ (B : ℕ) (t : QuadB (setup X) B),
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) t ≤
        16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K *
          ((B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)))

/-- Mirror of `RawF0` (line 787, "mirror"): `St = ∅`, every weighted row sum of `M^raw` is `≤ 16 ηm² ψm`. -/
def RawBk0 : Prop :=
  ∀ (X : Data) (k : Kern) (ηm ψm : ℝ) (good : State (setup X) → Prop),
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) →
    ∀ (I : Finset (Fin X.K)) (B : ℕ) (s : QuadB (setup X) B),
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) ∅ I B) s ≤ 16 * ηm ^ 2 * ψm

/-- Mirror of `RawF1`: `St ≠ ∅`, every weighted row sum of `M^raw` is `≤ C₁ ε`. -/
def RawBk1 : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 ηm ψm : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ s, good s → Test2 X s) →
    ∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ (B : ℕ) (s : QuadB (setup X) B),
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) s ≤
        16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K *
          ((B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)))

/-- T3 root. -/
def T3 : Prop := RawF0 ∧ RawF1 ∧ RawBk0 ∧ RawBk1

/-- Non-vacuity of T3 with `I ≠ ∅`, on the paper's matrix: there are data satisfying every hypothesis of
`RawF1` with `good = Good X k` (both tests), a quadruple `t` whose state is good and has two distinct
omission products (two distinct values of `DZ`, `Z = 1`), and a nonempty `I` with a nonzero weighted
column sum of `M^raw` at `t`. -/
def T3NonVac : Prop :=
  ∃ (X : Data) (k : Kern) (f v0 ηm ψm : ℝ),
    BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Vb X i) ∧ 1 ≤ f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧
    ∃ (St I : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B), I.Nonempty ∧
      Good X k t.1.1.1 ∧
      (∃ Dd Dd' : ℕ, IsOmission X (grp t.1.1.1) Dd ∧ IsOmission X (grp t.1.1.1) Dd' ∧ Dd ≠ Dd') ∧
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kRaw X k)) St I B) t ≠ 0

end Dirty
