import DirtyDefs

/-!
# T4 of Dirty: the comparison bound for `I = ∅` and its mirror (the paper line 810, first
sentence) and (eq:dirtynorm) (lines 793, 812), frozen statements. Imports `DirtyDefs` by name.
`Ψ^comp` enters only through the two properties line 810 uses: `|Ψ^comp| ≤ Cc L^{3A_0}/Y`, and
`Ψ^comp ≠ 0 → |t| ≤ Ct Y` with `t = det(z,z')/D`. The comparison bounds for `I` or `St` nonempty (line 810,
second and third sentences; they use (eq:box) from the proof of lem:clean) enter `DirtyNorm` as a named
hypothesis with constant `Cx`. The conclusion has the form `Reg.Root` consumes:
`IsBound (MB D AAA St I B) c` for the paper's `AAA = AAAof (setup X) good (kPsi X k)`.
-/

namespace Dirty

open Reg Count

/-- Line 810, first sentence: `F^comp ≤ 16 (2 Ct + 1) Cc L^{3A_0}` when `I = ∅`. -/
def CompF0 : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 Cc Ct : ℝ) (good : State (setup X) → Prop),
    1 ≤ k.Y → 0 ≤ Ct →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ (St : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B),
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St ∅ B) t ≤
        16 * (2 * Ct + 1) * Cc * L ^ (3 * A0)

/-- Line 810, first sentence, mirror: `Bk^comp ≤ 16 (2 Ct + 1) Cc L^{3A_0}` when `St = ∅`. -/
def CompBk0 : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 Cc Ct : ℝ) (good : State (setup X) → Prop),
    1 ≤ k.Y → 0 ≤ Ct →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ (I : Finset (Fin X.K)) (B : ℕ) (s : QuadB (setup X) B),
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) ∅ I B) s ≤
        16 * (2 * Ct + 1) * Cc * L ^ (3 * A0)

/-- (eq:dirtynorm), line 793 with the paragraph "Norms" (line 812): for `(St, I) ≠ (∅, ∅)`,
`‖M_B^{St,I}‖ ≤ C (ε^{1/2} + B^K L^{3A_0} (f^{-1/2} + Y^{-0.05}))` with `ε = B (J+1)^{-K} + B^K f^{-1/4} ≤ K+1`
and `C = 16 ηm² ψm max(1, v₀⁻¹)^K √(K+1) + 16 (2 Ct + 1) Cc + Cx`. Hypotheses: those of T3, the two
properties of `Ψ^comp`, and (named, line 810) the comparison bounds for `I ≠ ∅` and `St ≠ ∅`. -/
def DirtyNorm : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct Cx : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ s, good s → Test2 X s) →
    1 ≤ k.Y → 0 < L → 0 ≤ Ct → 0 ≤ Cx →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ B : ℕ, 1 ≤ B →
    (B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1 →
    (∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) B,
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) t ≤
        Cx * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) →
    (∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) B,
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) s ≤
        Cx * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) →
    ∀ (St I : Finset (Fin X.K)), ¬ (St = ∅ ∧ I = ∅) →
      IsBound (MB (setup X) (AAAof (setup X) good (kPsi X k)) St I B)
        ((16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K * Real.sqrt ((X.K : ℝ) + 1) +
            16 * (2 * Ct + 1) * Cc + Cx) *
          (Real.sqrt ((B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))) +
            (B : ℝ) ^ X.K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ)))))

/-- T4 root. -/
def T4 : Prop := CompF0 ∧ CompBk0 ∧ DirtyNorm

/-- Non-vacuity of T4 on the paper's matrix with the paper's comparison coefficient `cmpM1`: data
satisfying every hypothesis of `DirtyNorm` with `good = Good X k`, and a pair `(St, I) ≠ (∅, ∅)` for which
`M_B^{St,I}` has a nonzero entry. -/
def T4NonVac : Prop :=
  ∃ (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct Cx : ℝ) (B : ℕ),
    k.cmp = cmpM1 L A0 k.Y ∧
    BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Vb X i) ∧ 1 ≤ f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧
    1 ≤ k.Y ∧ 0 < L ∧ 0 ≤ Ct ∧ 0 ≤ Cx ∧
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) ∧
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) ∧
    1 ≤ B ∧
    (B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1 ∧
    (∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) B,
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I B) t ≤
        Cx * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) ∧
    (∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) B,
      rowW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I B) s ≤
        Cx * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) ∧
    ∃ (St I : Finset (Fin X.K)), ¬ (St = ∅ ∧ I = ∅) ∧
      MB (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) St I B ≠ 0

end Dirty
