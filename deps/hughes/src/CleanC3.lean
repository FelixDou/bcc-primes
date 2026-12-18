import CleanDefs
import CountT1
import BoxB1
import BoxB3

/-!
# C3 of Clean: lem:clean on the paper's data (the paper lines 736-772), frozen statements.

Imports `CleanDefs` and the byte-identical `CountT1.lean` (Dirty n4), `BoxB1.lean`
(Box n9) and `BoxB3.lean` (Box n15; n7 here). Their closed statements `Count.T1`
((eq:count), lines 650-653), `Box.B1` ((eq:box), lines 749-756) and `BoxB3.NormBound` (line 767, the
named hypothesis of C1) are named hypotheses of `C3`. No proofs.

`C3`: for every `X : Dirty.Data`, every `k : Dirty.Kern` with the paper's comparison coefficient
`k.cmp = Dirty.cmpM1 L A0 k.Y`, the hypotheses of the goal, and every `B : ℕ`,
`IsBound (M_B^{∅,∅}) (Cclean (L^{-A_0} log 2Y + Y^{-0.1} log 2Y + (1 + L^{3A_0}) f^{-1}))` with `Y = k.Y` and
`Cclean = Clean.Cclean K v_0 η_m ψ_m T_0 G_0 G_1` (CleanDefs), fixed before the data.

`C3NonVac`: an instance with `k.cmp = cmpM1` and `good = Good X k` where every hypothesis of `C3` holds and
`M_B^{∅,∅}` is nonzero.
-/

namespace Clean

open Reg Matrix

/-- C3, lem:clean (line 738) on the paper's data. -/
def C3 : Prop :=
  Count.T1 → Box.B1 → BoxB3.NormBound →
  ∀ (X : Dirty.Data) (k : Dirty.Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ),
    k.cmp = Dirty.cmpM1 L A0 k.Y →
    Dirty.BandHyp X → 0 < v0 → (∀ i, v0 ≤ Dirty.Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → 1 ≤ k.Y →
    1 ≤ L → 0 < A0 →
    (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
    (∀ x, T0 < |x| → k.ψ1 x = 0) →
    PsiRep k.ψ1 g G0 G1 →
    ∀ B : ℕ,
      IsBound (MB (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) ∅ ∅ B)
        (Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹))

/-- Non-vacuity of C3: every hypothesis of `C3` holds, with the paper's `cmpM1` and `Good`, and
`M_B^{∅,∅}` is nonzero. -/
def C3NonVac : Prop :=
  ∃ (X : Dirty.Data) (k : Dirty.Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ) (B : ℕ),
    k.cmp = Dirty.cmpM1 L A0 k.Y ∧
    Dirty.BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Dirty.Vb X i) ∧ 1 ≤ f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧ 1 ≤ k.Y ∧
    1 ≤ L ∧ 0 < A0 ∧
    (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧
    (∀ x, T0 < |x| → k.ψ1 x = 0) ∧
    PsiRep k.ψ1 g G0 G1 ∧
    MB (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) ∅ ∅ B ≠ 0

end Clean
