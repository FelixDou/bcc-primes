import CleanDefs
import CountT1
import BoxB1
import BoxB3

/-!
# Pieces of C3 (lem:clean, the paper lines 736-772), frozen statements; no proofs.

Imports `CleanDefs` and the byte-identical `CountT1.lean` (Dirty n4, sha256 b7b849da...),
`BoxB1.lean` (Box n9, sha256 281b4ec5...) and `BoxB3.lean` (Box n15, sha256 57436485...,
here n7), whose closed statements `Count.T1`, `Box.B1` and `BoxB3.NormBound` appear as named hypotheses
(`BoxB3.NormBound` only because C1, `CleanC1.C1` of n10, assumes it).

Chain (see the statement map): `Compress` reduces `M_B^{∅,∅}` to the matrix `N` on all states;
`SharedDecomp` reduces `N` to the blocks `TH` at the shared entries `H`; `TH = Tenl - (Tenl - TH)`, with
`EnlErr` for `Tenl - TH` (fed by `CmpBound`) and `BlockRed` for `Tenl` (fed by `E0Bound`, which comes from
C1, C2 and `CmpIdent`); `BoundOps` does the arithmetic.
-/

namespace Clean

open Reg Matrix

/-- Two facts about `Reg.IsBound`: the triangle inequality for a difference, and monotonicity in the bound. -/
def BoundOps : Prop :=
  (∀ (m n : Type) [Fintype m] [Fintype n] (A B : Matrix m n ℂ) (c1 c2 : ℝ),
    IsBound A c1 → IsBound B c2 → IsBound (A - B) (c1 + c2)) ∧
  (∀ (m n : Type) [Fintype m] [Fintype n] (A : Matrix m n ℂ) (c1 c2 : ℝ),
    IsBound A c1 → c1 ≤ c2 → IsBound A c2)

/-- P1, compression (lines 741-745), for every `Reg.Setup` and every `AAA`: `M^{∅,∅}` preserves `(E, λ)`
and on each `(E, λ)` it is the restriction of `N` to the states whose `G` avoids `E`; so a bound for `N`
bounds `M_B^{∅,∅}` for every `B`. -/
def Compress : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (B : ℕ) (c : ℝ),
    IsBound (Nmat D AAA) c → IsBound (MB D AAA ∅ ∅ B) c

/-- P2, the shared entries (line 747, unordered form), for every `Reg.Setup` and every `AAA` vanishing off
joined pairs: `N = (J+1)^{-K} ∑_H ι_H TH_H ι_H^*` over the shared sets `H`, and every state lies above
exactly `(J+1)^K` of them; so a common bound for the blocks `TH_H` bounds `N`. -/
def SharedDecomp : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (M : ℝ),
    0 ≤ M → JoinedSupport D AAA →
    (∀ H : Finset D.S, IsShared D H → IsBound (TH D AAA H) M) →
    IsBound (Nmat D AAA) M

/-- P3, the enlargement error (line 771): `‖T^enl - T‖ ≤ 64 K (2|T_0|+1) η_m² ψ_m v_0^{-1} (1 + L^{3A_0}) f^{-1}`
at every shared `H`, by the weighted Schur test with weight `√m(b)`, (eq:count), `∑_p ν_i(p) ≤ 1` and
`ν_i(p) < 1/(v_0 f)`. The comparison coefficient enters only through `|cmp n| ≤ 4 L^{3A_0}/Y`. -/
def EnlErr : Prop :=
  Count.T1 →
  ∀ (X : Dirty.Data) (k : Dirty.Kern) (L A0 f v0 ηm ψm T0 : ℝ) (H : Finset (Dirty.setup X).S),
    Dirty.BandHyp X → 0 < v0 → (∀ i, v0 ≤ Dirty.Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → 1 ≤ k.Y →
    (∀ x, T0 < |x| → k.ψ1 x = 0) →
    (∀ n : ℤ, ‖k.cmp n‖ ≤ 4 * L ^ (3 * A0) / k.Y) →
    IsShared (Dirty.setup X) H →
    IsBound (Tenl X k H -
        TH (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) H)
      (Cschur X.K v0 ηm ψm T0 * (1 + L ^ (3 * A0)) * f⁻¹)

/-- P4a, the measure of `M_1` (line 642): `|∫_{M_1} e(θn) dθ| ≤ |M_1| ≤ 4 L^{3A_0}/Y`. -/
def CmpBound : Prop :=
  ∀ (L A0 Y : ℝ) (n : ℤ), 1 ≤ L → 0 < A0 → 1 ≤ Y →
    ‖Dirty.cmpM1 L A0 Y n‖ ≤ 4 * L ^ (3 * A0) / Y

/-- P4b, raw minus comparison (line 757): `1_{n=0} - ∫_{M_1} e(θn) dθ = ∫_{[0,1) \ M_1} e(θn) dθ`. -/
def CmpIdent : Prop :=
  ∀ (L A0 Y : ℝ) (n : ℤ),
    (if n = 0 then (1 : ℂ) else 0) - Dirty.cmpM1 L A0 Y n =
      ∫ θ in Set.Ico (0 : ℝ) 1 \ Dirty.M1 L A0 Y,
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

/-- P5, the block reduction (lines 749-758): at every shared `H`, `T^enl` is block-sparse over the classes
(interval of `z_2/τ(z)` of length `(512|T_0|+1) d_0 Y`, lines `[z]_p` at `p ∣ ∏ H`), each class meeting at
most 3 others; each block is, through `z = B_D k` from `Box.B1` with `Ct T_0`, a compression of
`(d_0/D) diag(μ) E_0 diag(μ')` with `|μ| ≤ η_m v_0^{-K/2}`. So a bound `M` for every `E_0` on the boxes of
`Box.B1` (constant `Cb T_0`), both signs `ε` and every finite `W`, gives `‖T^enl‖ ≤ 3 η_m² v_0^{-K} M`. -/
def BlockRed : Prop :=
  Box.B1 →
  ∀ (X : Dirty.Data) (k : Dirty.Kern) (v0 ηm T0 M : ℝ) (H : Finset (Dirty.setup X).S),
    Dirty.BandHyp X → 0 < v0 → (∀ i, v0 ≤ Dirty.Vb X i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
    (∀ x, T0 < |x| → k.ψ1 x = 0) → 1 ≤ k.Y → 0 ≤ M →
    IsShared (Dirty.setup X) H →
    (∀ (A A' : ℝ) (ε : ℤ) (W : Finset ℤ), 1 ≤ A → 1 ≤ A' →
      A * A' ≤ Cb T0 * k.Y → A ≤ Cb T0 * k.Y ^ (0.8 : ℝ) → A' ≤ Cb T0 * k.Y ^ (0.8 : ℝ) →
      (ε = 1 ∨ ε = -1) → IsBound (E0 k A A' ε W) M) →
    IsBound (Tenl X k H) (3 * ηm ^ 2 * (v0⁻¹) ^ X.K * M)

/-- P6, the bound for `E_0` (lines 759-769), the form in which C3 consumes C1 and C2: for the paper's
comparison coefficient and a box with `1 ≤ A, A'`, `A A' ≤ C Y`, `A, A' ≤ C Y^{0.8}`,
`‖E_0‖ ≤ Cone C G_0 G_1 (L^{-A_0} log 2Y + Y^{-0.1} log 2Y)`. -/
def E0Bound : Prop :=
  BoxB3.NormBound →
  ∀ (k : Dirty.Kern) (L A0 G0 G1 Cbox A A' : ℝ) (g : ℝ → ℂ) (ε : ℤ) (W : Finset ℤ),
    k.cmp = Dirty.cmpM1 L A0 k.Y → 1 ≤ L → 0 < A0 → 1 ≤ k.Y → PsiRep k.ψ1 g G0 G1 →
    1 ≤ A → 1 ≤ A' → A * A' ≤ Cbox * k.Y →
    A ≤ Cbox * k.Y ^ (0.8 : ℝ) → A' ≤ Cbox * k.Y ^ (0.8 : ℝ) →
    (ε = 1 ∨ ε = -1) →
    IsBound (E0 k A A' ε W)
      (Cone Cbox G0 G1 *
        (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)))

end Clean
