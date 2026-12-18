import DirtyT4

/-!
# B2 of Box: the comparison bounds of lem:dirty for nonempty masks, frozen statements

the paper line 810, from "If I ≠ ∅" to the end of the paragraph "Comparison", together with the
mirror statement for `Bk^comp` announced in lem:dirty (line 793). Imports the frozen `DirtyT4` of
Dirty by name (byte-identical, sha256 29b04f1c...), and through it `DirtyDefs`, `DirtyGen`,
`RegDefs` and `CountDefs`. Nothing frozen there is restated here. No proofs.

* `CxB2 K v0 Ct Cc = 64 Cc (Ct + 16)^2 max(1, v0⁻¹)^K` is the constant. It depends only on `K`, `v0`,
 `Ct` and `Cc`.
* `B2Col` is the weighted column-sum bound (`F^comp`, line 777) of the comparison matrix
 `M_B^{St,I}` for `I ≠ ∅`, and `B2Row` the weighted row-sum bound (`Bk^comp`) for `St ≠ ∅`.
 Each is the corresponding named hypothesis of `Dirty.DirtyNorm`, written in exactly the form that
 `DirtyNorm` takes, with `Cx := CxB2 X.K v0 Ct Cc`. Their hypotheses are the ones from `DirtyNorm`'s
 list that the bound needs, with `good → Test1` (the first test (4.14), line 655) in place of
 `good → Test2`. The goodness predicate is otherwise arbitrary; the paper's `Good X k` is one.
* `B2 = B2Col ∧ B2Row`.
* `B2NonVac` asks for an instance with the paper's `Good X k` and the paper's comparison coefficient
 `cmpM1`. Every hypothesis of `B2Col` and `B2Row` must hold there, and some weighted column sum with
 `I ≠ ∅` and some weighted row sum with `St ≠ ∅` of the comparison matrix must be nonzero.
* `B2Pins` pins values of `CxB2`.
-/

namespace BoxB2

open Reg Count Dirty

/-- The constant of B2: `Cx = 64 Cc (Ct + 16)^2 max(1, v0⁻¹)^K`. -/
noncomputable def CxB2 (K : ℕ) (v0 Ct Cc : ℝ) : ℝ :=
  64 * Cc * (Ct + 16) ^ 2 * (max 1 v0⁻¹) ^ K

/-- Line 810, "If I ≠ ∅": `F^comp ≤ Cx B^K L^{3A_0} (f^{-1} + Y^{-0.1})`. This is the first named
hypothesis of `Dirty.DirtyNorm`, verbatim, with `Cx = CxB2 X.K v0 Ct Cc`, for every goodness predicate
that implies the first test. -/
def B2Col : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 L A0 Cc Ct : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ s, good s → Test1 X k s) → 1 ≤ k.Y → 0 ≤ Ct →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ B : ℕ,
    ∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) B,
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) t ≤
        CxB2 X.K v0 Ct Cc * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))

/-- The mirror, `Bk^comp ≤ Cx B^K L^{3A_0} (f^{-1} + Y^{-0.1})` for `St ≠ ∅` (lem:dirty, line 793;
"the sum for Bk is the mirror image", line 784). This is the second named hypothesis of
`Dirty.DirtyNorm`, verbatim, with `Cx = CxB2 X.K v0 Ct Cc`. -/
def B2Row : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 L A0 Cc Ct : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ s, good s → Test1 X k s) → 1 ≤ k.Y → 0 ≤ Ct →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ B : ℕ,
    ∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) B,
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) s ≤
        CxB2 X.K v0 Ct Cc * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))

/-- B2 root: both comparison bounds. -/
def B2 : Prop := B2Col ∧ B2Row

/-- Non-vacuity of B2 on the paper's comparison matrix: data with the paper's comparison coefficient
`k.cmp = cmpM1 L A0 k.Y` and the paper's goodness `Good X k`, satisfying every hypothesis of `B2Col`
and `B2Row`, together with a dirty mask pair `St, I`, both nonempty, at which a weighted column sum and a
weighted row sum of `M_B^{St,I}` with the comparison kernel are nonzero. -/
def B2NonVac : Prop :=
  ∃ (X : Data) (k : Kern) (f v0 L A0 Cc Ct : ℝ) (B : ℕ),
    k.cmp = cmpM1 L A0 k.Y ∧
    BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Vb X i) ∧ 1 ≤ f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ s, Good X k s → Test1 X k s) ∧ 1 ≤ k.Y ∧ 0 ≤ Ct ∧
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) ∧
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) ∧
    ∃ (St I : Finset (Fin X.K)) (s t : QuadB (setup X) B), St.Nonempty ∧ I.Nonempty ∧
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I B) t ≠ 0 ∧
      rowW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I B) s ≠ 0

/-- Pins: values of `CxB2`, including `max 1 v0⁻¹ = 1` for `v0 ≥ 1` and the empty power at `K = 0`. -/
def B2Pins : Prop :=
  CxB2 1 (1 / 100) 4 4 = 10240000 ∧ CxB2 0 (1 / 100) 4 4 = 102400 ∧
  CxB2 3 (1 / 2) 0 1 = 131072 ∧ CxB2 2 2 0 1 = 16384 ∧ CxB2 5 (1 / 3) 1 0 = 0

end BoxB2
