import EngAsmDefs
import TypeIDefs

/-!
# Frozen statements for the top-level audit's bridge pack (Cofactor)

The three closed Props below are the exact types of the three theorems of `TypeICheck.lean`,
providing the Type I bridge interface.
UNCHANGED as their proof: `TypeICheck.av_eq`, `TypeICheck.bands_of`, `TypeICheck.vb_of`. Only statements; no proofs.

* `AvEq` : `TypeI.av a = EngineEnd.aval a` for every tuple (so `TypeI.Fb` sums over the tuples of `EngineAsm.EngSum`).
* `BandsOf` : for `c ≥ 2`, `C_♭ > 0`, `1 < log x`, the four band hypotheses of the frozen `EngineAsm.EngineBody`
 (and of `Cof.CofBody`) give `TypeI.Bands X x θ ((log x)^{C_♭})`: disjoint bands, `L^{C_♭} < p ≤ exp(L^θ)`.
* `VbOf` : `EngineAsm.VIn` gives, for `c ≥ 2`, `v1` and `W0` with `Vb X i ≤ v1` for every band of that form once
 every `w_i ≥ W0` (the hypothesis `Vb ≤ v1` of `TypeI.ApBody` and `TypeI.TypeIBody`).
-/

namespace CofBridge

open Dirty EngineEnd

/-- `TypeICheck.av_eq`. -/
def AvEq : Prop := ∀ {X : Data} (a : Tup X), TypeI.av a = aval a

/-- `TypeICheck.bands_of`. -/
def BandsOf : Prop :=
  ∀ (c θ Cflat x : ℝ), 2 ≤ c → 0 < Cflat → 1 < Real.log x → ∀ (X : Data),
    (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
    (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
    (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
    (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
    TypeI.Bands X x θ (Real.log x ^ Cflat)

/-- `TypeICheck.vb_of`. -/
def VbOf : Prop :=
  EngineAsm.VIn → ∀ c : ℝ, 2 ≤ c →
    ∃ v1 W0 : ℝ, ∀ (X : Data),
      (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ i : Fin X.K, W0 ≤ X.w i) → ∀ i : Fin X.K, Vb X i ≤ v1

end CofBridge
