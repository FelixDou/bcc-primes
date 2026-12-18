import Moduli2Defs
import ModuliPlan

/-!
# Plan of Moduli2: the four required intermediates (statements only, no proofs)

Imports the frozen `Moduli2Defs` (with `FundLemmaDefs`, `ModuliDefs`) and the pack's `ModuliPlan`, of which ONLY the
parameters are used: `k κ = min (κ/2) (1/10)`, `w N κ x i = (log x)^(k κ) * 16^i` for `i : Fin (N+1)` (so `K = N + 1`
bands `band 2 (w N κ x i)`, `c = 2`, `t_i = i`), and `W B x = (log x)^(max B 1)` (the sifting level).
Throughout `ν = 2`; a tuple `a` takes one prime from each band, and `a` also denotes the product of its primes.

* (i) `OneTuple` : steps (1)-(4), the model's lower bound for ONE tuple, from `APIn`, `FundLemma.Lower`,
 `DyadicIn`, `BandEst`.
* (ii) `TupleSum` : step (5), the sum over the tuples and the primes `h`, from (i) and `BandEst`.
* (iii) `PrimePairs` : step (6) and the first half of (7), the count of pairs `(a, h)` with `a h - 2` prime, from
 `CofIn` and (ii).
* (iv) `LargeCount` : the second half of (7), the count of the primes of `(x, 2x]` with `LargeFactor`, from (iii).

The root (`Moduli2.Main` from (i)-(iv), with step (8)) is a separate file.

Quantifiers. (i) and (ii) hold for EVERY fixed `κ > 0`, `B` and `N`; their constants and thresholds are chosen after
`κ, B, N` and before `x` and the tuple. `CofIn` is used in (iii) only, which chooses `B` and `N` itself (from `CofIn` at
`A = 2`, `c = 2`, `θ = 1/4`, exponent `k κ`) and instantiates (ii) there; (iii) and (iv) are quantified over `κ` only.
-/

namespace Moduli2Plan

open Finset ModuliPlan

/-- The tuples: one prime from each band `band 2 (w N κ x i)`, `i : Fin (N+1)`. This is the index type of the sum in
`Moduli.Sh (N+1) 2 (w N κ x)`. -/
abbrev Tuples (N : ℕ) (κ x : ℝ) : Type := (i : Fin (N+1)) → {p : ℕ // p ∈ Moduli.band 2 (w N κ x i)}

/-- The product of the primes of a tuple. -/
def tupleProd {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) : ℕ := ∏ i, (a i).1

/-- `a h - 2` as an integer, written as in `Moduli.Sh` at `ν = 2`. -/
def shift (a h : ℕ) : ℤ := ((a * h : ℕ) : ℤ) - 2

/-- The primes `h` with `x < a h - 2 ≤ 2x` (the primes of `I_a`). The cut `h ≤ ⌊2x⌋ + 2` is the range of `CofIn` at
`ν = 2` and removes nothing when `a ≥ 1` and `x ≥ -1`. -/
noncomputable def hPrimes (x : ℝ) (a : ℕ) : Finset ℕ :=
  (Icc 1 (⌊2 * x⌋₊ + 2)).filter fun h : ℕ =>
    h.Prime ∧ x < ((shift a h : ℤ) : ℝ) ∧ ((shift a h : ℤ) : ℝ) ≤ 2 * x

/-- The model sum of one tuple product `a`: `∑_{h prime, x < a h - 2 ≤ 2x} Λ_W(a h - 2)` with `W = W B x`.
For `x ≥ 0` every argument `a h - 2` is `≥ 1` (so `Lw W 0` never occurs). -/
noncomputable def modelSum (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ hPrimes x a, Moduli.Lw (W B x) (shift a h).toNat

/-- The model mass at `h`: the real part of `S_h` for `G = Λ_W`, `W = W B x`, `ν = 2`, over the `N + 1` bands. -/
noncomputable def lwMass (N : ℕ) (B κ x : ℝ) (h : ℕ) : ℝ :=
  (Moduli.Sh (N+1) 2 (w N κ x) (fun n : ℕ => ((Moduli.Lw (W B x) n : ℝ) : ℂ)) 2 x h).re

/-- The pairs `(a, h)`: `a` a tuple, `h ≤ ⌊2x⌋ + 2` a prime, `x < a h - 2 ≤ 2x`, and `a h - 2` prime. -/
noncomputable def pairSet (N : ℕ) (κ x : ℝ) : Finset (Tuples N κ x × ℕ) :=
  (univ ×ˢ Icc 1 (⌊2 * x⌋₊ + 2)).filter fun ah : Tuples N κ x × ℕ =>
    ah.2.Prime ∧ x < ((shift (tupleProd ah.1) ah.2 : ℤ) : ℝ) ∧ ((shift (tupleProd ah.1) ah.2 : ℤ) : ℝ) ≤ 2 * x ∧
      (shift (tupleProd ah.1) ah.2).toNat.Prime

/-! ## (i) Steps (1)-(4): the model's lower bound for one tuple -/

/-- For every fixed `κ > 0`, `B`, `N` there are `m > 0` and `x1` such that for every `x ≥ x1` and EVERY tuple `a`:
`m x / (a log x) ≤ ∑_{h prime, x < a h - 2 ≤ 2x} Λ_W(a h - 2)`, `W = W B x` (in the route `m = c0/16`). -/
def OneTupleBody : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ (B : ℝ) (N : ℕ), ∃ m x1 : ℝ, 0 < m ∧ ∀ x : ℝ, x1 ≤ x →
    ∀ a : Tuples N κ x, m * x / ((tupleProd a : ℝ) * Real.log x) ≤ modelSum B x (tupleProd a)

/-- (i): from primes in progressions, the fundamental lemma, primes in dyadic intervals and the band estimate. -/
def OneTuple : Prop :=
  Moduli.APIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → OneTupleBody

/-! ## (ii) Step (5): the sum over the tuples and the primes `h` -/

/-- For every fixed `κ > 0`, `B`, `N` there are `m > 0` and `x2` such that for every `x ≥ x2`:
`m x / log x ≤ ∑_{h ≤ ⌊2x⌋ + 2 prime} Re S_h(Λ_W)`, `W = W B x` (in the route `m = (c0/16) 2^(-(N+1))`). -/
def TupleSumBody : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ (B : ℝ) (N : ℕ), ∃ m x2 : ℝ, 0 < m ∧ ∀ x : ℝ, x2 ≤ x →
    m * x / Real.log x ≤ ∑ h ∈ (Icc 1 (⌊2 * x⌋₊ + 2)).filter Nat.Prime, lwMass N B κ x h

/-- (ii): from (i) and the band estimate. -/
def TupleSum : Prop := OneTupleBody → Moduli.BandEst → TupleSumBody

/-! ## (iii) Step (6) and the first half of (7): the pairs with `a h - 2` prime -/

/-- For every `κ > 0` there are `N` (from `CofIn`), `m > 0` and `x3` such that for every `x ≥ x3` there are at least
`m x / (log x)^2` pairs `(a, h)`, `h` prime, with `x < a h - 2 ≤ 2x` and `a h - 2` prime. -/
def PrimePairsBody : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∃ m x3 : ℝ, 0 < m ∧ ∀ x : ℝ, x3 ≤ x →
    m * x / Real.log x ^ 2 ≤ ((pairSet N κ x).card : ℝ)

/-- (iii): from Theorem thm:cofactor (`CofIn`) and (ii). -/
def PrimePairs : Prop := Moduli.CofIn → TupleSumBody → PrimePairsBody

/-! ## (iv) The second half of (7): the primes of `(x, 2x]` with a large prime factor of `p + 2` -/

/-- For every `κ > 0` there are `m > 0` and `x4` such that for every `x ≥ x4` at least `m x / (log x)^2` primes
`p ∈ (x, 2x]` have `LargeFactor κ p`. -/
def LargeCountBody : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ m x4 : ℝ, 0 < m ∧ ∀ x : ℝ, x4 ≤ x →
    m * x / Real.log x ^ 2 ≤ (((Moduli2.good κ (2 * x)).filter fun p : ℕ => x < (p : ℝ)).card : ℝ)

/-- (iv): from (iii). -/
def LargeCount : Prop := PrimePairsBody → LargeCountBody

/-! ## Pin on the plan's own definitions -/

/-- `shift 3 5 = 13`. `x = 13`, `a = 3`: the prime `h = 5` gives `13`, not `> 13` (the lower end is strict), and
`h = 7` gives `19`. `x = 10`, `a = 3`: `h = 6` gives `16 ∈ (10, 20]` but `6` is not prime. `x = 19/2`, `a = 3`: the prime
`h = 7` gives `19 = 2x` (the upper end is included). `x = 21/2`, `a = 1`: the prime `h = 23 = ⌊2x⌋ + 2` gives `21 = 2x`
(the cut removes nothing). -/
def PlanPin : Prop :=
  shift 3 5 = 13 ∧ hPrimes 13 3 = {7} ∧ hPrimes 10 3 = {5, 7} ∧ hPrimes (19 / 2) 3 = {5, 7} ∧
    hPrimes (21 / 2) 1 = {13, 17, 19, 23}

end Moduli2Plan
