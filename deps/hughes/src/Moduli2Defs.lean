import Mathlib
import FundLemmaDefs
import ModuliDefs

/-!
# Frozen definitions for Moduli2 (the paper, Corollary cor:moduli, SECOND sentence, line 192; proof at
line 508)

"In particular `P^+(p+2) ≥ p exp(-(log p)^κ)` for `≫ π(x)/log x` primes `p ≤ x`", for every fixed `κ > 0`.

Imports Mathlib and the frozen `FundLemmaDefs`, `ModuliDefs` only. Only definitions; no proofs.

* `LargeFactor κ p` : `p + 2` has a prime factor `q ≥ p exp(-(log p)^κ)`; this is `P^+(p+2) ≥ p exp(-(log p)^κ)`.
* `good κ x` : the primes `p ≤ x` with `LargeFactor κ p`.
* `Body` : for every `κ > 0` there are `c > 0` and `x0` with `#good κ x ≥ c π(x)/log x` for `x ≥ x0`.

The five hypotheses of the target are those of `Moduli.Main` (frozen in `ModuliDefs`), each the text of a statement
that is already kernel-checked outside this stage; none is to be proved here.

Target: `Main := Moduli.CofIn → Moduli.APIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → Body`.
-/

namespace Moduli2

open Finset

/-- `p + 2` has a prime factor `q` with `q ≥ p exp(-(log p)^κ)`. -/
def LargeFactor (κ : ℝ) (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ p + 2 ∧ (p : ℝ) * Real.exp (-(Real.log (p : ℝ) ^ κ)) ≤ (q : ℝ)

open Classical in
/-- The primes `p ≤ x` with `LargeFactor κ p`. -/
noncomputable def good (κ x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ LargeFactor κ p

/-- Corollary cor:moduli, second sentence (line 192). -/
def Body : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
    c * (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log x ≤ ((good κ x).card : ℝ)

/-- The second sentence of Corollary cor:moduli from Theorem thm:cofactor and four classical facts. -/
def Main : Prop :=
  Moduli.CofIn → Moduli.APIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → Body

/-- Pin on `LargeFactor`. `p = 19`, `κ = 0`: the bound is `19/e = 6.98…` and `21 = 3·7` (it is `p + 2`, not
`p + 1 = 20`; the exponent is `(log p)^κ`, not `κ log p`, which would give the bound `19`; the bound is on `p`, not
on `p + 2`). `p = 11`, `κ = 0`: `13` is prime (it is `p + 2`, not `p - 2 = 9`; the sign of the exponent). `p = 23`,
`κ = 0`: `25 = 5²` and `5 < 23/e` (the bound is there; `q` divides `p + 2`, not `p`; `q` is prime). `p = 23`,
`κ = 1`: the bound is `1` (the exponent is `(log p)^κ`, not `(log p)^(-κ)`). `p = 7`, `(log 7)^κ = log(7/3)`: the
bound is exactly `3 = P^+(9)` (the inequality is not strict). -/
def FactorPin : Prop :=
  LargeFactor 0 19 ∧ LargeFactor 0 11 ∧ ¬ LargeFactor 0 23 ∧ LargeFactor 1 23 ∧
    LargeFactor (Real.log (Real.log (7 / 3)) / Real.log (Real.log 7)) 7

/-- Pin on `good`: the range includes `p = ⌊x⌋`; it ends at the floor, not the ceiling; `p` is prime. -/
def GoodPin : Prop := 19 ∈ good 0 19 ∧ 19 ∉ good 0 (37 / 2) ∧ 4 ∉ good 0 5 ∧ 23 ∉ good 0 23

end Moduli2
