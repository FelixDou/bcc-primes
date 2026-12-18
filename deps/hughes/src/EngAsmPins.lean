import EngAsmDefs

/-!
# Pins for Engine (the paper lines 829-835, 881-883; step 1 of the stage goal)

Imports the frozen `EngAsmDefs` by name. Only closed `Prop` definitions; no proofs.
Items 1-4 are the four items of step 1 of the stage goal. Items marked ADDED are not in that list.

* `AlphaZero` (item 1): `EngSum = 0` when `α = 0`.
* `NoPrime` (item 1): `EngSum = 0` when some band has no prime.
* `NoJ` (item 2): `EngSum` does not depend on the field `J` of `X`.
* `BandsOnly` (item 2, ADDED in this form): `EngSum` depends on `X` only through `K` and the bands, so not on
 `J`, `w`, `ρ`, `Zz` or `W`.
* `Value` (item 3): for EVERY `X` with `K = 2` and bands `{2, 4}`, `{1, 3, 5}` (primes `{2}`, `{3, 5}`), at
 `ν = -12`, `M = 7/4` (so `1 ≤ m ≤ 3`), `N = 3` (so `1 ≤ k ≤ 6`), `γ h = h + 2i`, `ξ p = p + i`,
 `α m = m + i`, `β k = k - i`, `EngSum = -1382 + 974 i`. The ten nonzero terms `(a, m, k, h)` are
 `(6,1,6,-1) (6,2,3,-1) (6,2,6,0) (6,3,2,-1) (6,3,4,0) (6,3,6,1) (10,1,2,-1) (10,2,1,-1) (10,2,6,0)
 (10,3,4,0)`: eight have `h ≤ 0`, so the sum over `h` runs over all integers.
* `SigProd` (item 4): `sig ξ (aval a) = ∏ i, ξ (a i)` when the bands are pairwise disjoint.
* `BandForm` (ADDED): the band set of the hypotheses of `EngineBody` and `VIn`,
 `(range (⌊e^{c w}⌋₊ + 1)).filter (p prime ∧ e^w < p)`, at `w = log 2`, `c = log 5 / log 2` (`c ≥ 2`) is
 `{3, 5}`: the primes of `(e^w, e^{c w}] = (2, 5]`, left end excluded, right end included.
-/

namespace EngineAsmPins

open Dirty EngineEnd EngineAsm

/-- Item 1 (line 833): `EngSum` vanishes when `α = 0`. -/
def AlphaZero : Prop :=
  ∀ (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (β : ℤ → ℂ),
    EngSum X ν M N γ ξ (fun _ => 0) β = 0

/-- Item 1 (line 833): `EngSum` vanishes when some band has no prime (then `A_T` is empty). -/
def NoPrime : Prop :=
  ∀ (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    (∃ i : Fin X.K, ∀ p ∈ X.band i, ¬ p.Prime) → EngSum X ν M N γ ξ α β = 0

/-- Item 2: `EngSum` does not depend on the field `J` of `X`. -/
def NoJ : Prop :=
  ∀ (X : Data) (J' : ℕ) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    EngSum { X with J := J' } ν M N γ ξ α β = EngSum X ν M N γ ξ α β

/-- Item 2, ADDED in this form: `EngSum` depends on `X` only through `K` and the bands (not on `J`, `w`, `ρ`,
`Zz`, `W`). -/
def BandsOnly : Prop :=
  ∀ (X X' : Data) (hK : X.K = X'.K), (∀ i : Fin X.K, X.band i = X'.band (Fin.cast hK i)) →
    ∀ (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
      EngSum X ν M N γ ξ α β = EngSum X' ν M N γ ξ α β

/-- Item 3 (line 833): one explicit value, for every `X` with these two bands; terms with `h = -1, 0, 1`. -/
def Value : Prop :=
  ∀ X : Data, X.K = 2 →
    (∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {2, 4} else {1, 3, 5}) →
    EngSum X (-12) (7 / 4) 3 (fun h => (h : ℂ) + 2 * Complex.I) (fun p => (p : ℂ) + Complex.I)
      (fun m => (m : ℂ) + Complex.I) (fun k => (k : ℂ) - Complex.I) = -1382 + 974 * Complex.I

/-- Item 4 (line 883, `ξ` multiplicative on `A_T`): `ξ(a) = ∏ ξ(a_i)` when the bands are pairwise disjoint. -/
def SigProd : Prop :=
  ∀ X : Data, (∀ i j : Fin X.K, i ≠ j → Disjoint (X.band i) (X.band j)) →
    ∀ (ξ : ℕ → ℂ) (a : Tup X), sig ξ (aval a) = ∏ i, ξ (a i).1

/-- ADDED: the band set of `EngineBody` and `VIn` at `w = log 2`, `c = log 5 / log 2` is the primes of `(2, 5]`. -/
def BandForm : Prop :=
  (Finset.range (⌊Real.exp ((Real.log 5 / Real.log 2) * Real.log 2)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (Real.log 2) < (p : ℝ)) = {3, 5}

/-- All pins. -/
def Pins : Prop := AlphaZero ∧ NoPrime ∧ NoJ ∧ BandsOnly ∧ Value ∧ SigProd ∧ BandForm

end EngineAsmPins
