import Mathlib

/-!
# VsumDefs: the band sum of Mertens

the paper (sha256 306c6a03fb491f70...), line 640:
`P_i = {p : e^{w_i} < p <= e^{c w_i}}`, `V_i = sum_{p in P_i} 1/p = log c + o(1)`.

`Band.Vsum c w` is the goal's binding term with one change: the binder of the filter's
predicate is annotated, `fun p : ℕ =>` where the goal writes `fun p =>`. Nothing else differs.
The goal's term copied character for character does not elaborate in this Mathlib (56a00585):
the ascription `(p : ℝ)` fixes the binder's type to `ℝ`, so the filter expects a `Finset ℝ`
and `p.Prime` is looked up as `Real.Prime` (errors "Application type mismatch ... expected to
have type Finset ℝ" and "Invalid field `Prime`"). With the annotation, `p : ℕ`, the `1` in
`range (_ + 1)` is a natural number, and the summand is the real quotient `(1 : ℝ) / (p : ℝ)`:
the sum of `1 / p` over the natural numbers `p` with `p ≤ ⌊exp (c * w)⌋₊`
(that is, `p ∈ Finset.range (⌊exp (c * w)⌋₊ + 1)`), `p` prime and `exp w < p`.

`Band.VsumPins` holds closed pins on that term. Every file that uses the band sum imports this
file and does not write the band sum again. This file holds definitions and closed
propositions, and no proofs.
-/

namespace Band

/-- The band sum `V = ∑_{e^w < p ≤ e^{c w}} 1/p` (line 640), the goal's binding term with the
binder annotation `p : ℕ`. -/
noncomputable def Vsum (c w : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p

/-- Closed pins on the band sum.
(0) `Vsum c w` is the binding term (with the binder annotation above), for every real `c` and
 `w` (true by `rfl`).
(1) Membership, for every real `c` and `w` (so in particular for `c ≥ 1`, `w ≥ 0`): a natural
 number `p` lies in the Finset iff `p` is prime and `exp w < p ≤ exp (c * w)`. No hypothesis
 on `c` or `w` is needed: `exp (c * w) > 0`, so the natural floor never truncates, and
 `p < ⌊y⌋₊ + 1 ↔ (p : ℝ) ≤ y` for every `y ≥ 0`.
(2) At `c = 2`, `w = log 7 / 2` (so `exp (c * w) = 7`, prime, upper end included, and
 `exp w = √7`) the Finset is exactly `{3, 5, 7}`.
(3) At `c = 2`, `w = log 5` (so `exp w = 5`, prime, lower end excluded, and `exp (c * w) = 25`)
 the Finset is exactly `{7, 11, 13, 17, 19, 23}`.
(4) Non-vacuity at `c = 2`: `Vsum 2 (log 5) ≠ 0`; with the exact values
 `Vsum 2 (log 7 / 2) = 1/3 + 1/5 + 1/7` and
 `Vsum 2 (log 5) = 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23` (real division: the summand
 `(1 : ℝ) / p` is not the natural-number quotient, which would be `0`).
(5) Edge behaviour. `Vsum c w = 0` whenever `c * w ≤ w`: the band `(e^w, e^{cw}]` is empty;
 this covers `c = 1` (every `w`), `w = 0` (every `c`), `c < 1` with `w ≥ 0`, and `c ≥ 1`
 with `w ≤ 0`. `Vsum c w ≥ 0` for every `c`, `w`. For `c < 0` and `w < 0` one has
 `c * w > 0 > w` and the term is the sum over all primes up to `exp (c * w)`, which is not a
 band of the paper's kind: `Vsum (-2) (-(log 7 / 2)) = 1/2 + 1/3 + 1/5 + 1/7`. -/
def VsumPins : Prop :=
  (∀ c w : ℝ, Vsum c w =
      ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p) ∧
  (∀ c w : ℝ, ∀ p : ℕ,
      p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ↔
        p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w)) ∧
  (∀ c w : ℝ, c = 2 → w = Real.log 7 / 2 →
      (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
        {3, 5, 7}) ∧
  (∀ c w : ℝ, c = 2 → w = Real.log 5 →
      (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
        {7, 11, 13, 17, 19, 23}) ∧
  Vsum 2 (Real.log 5) ≠ 0 ∧
  Vsum 2 (Real.log 7 / 2) = 1 / 3 + 1 / 5 + 1 / 7 ∧
  Vsum 2 (Real.log 5) = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 ∧
  (∀ c w : ℝ, c * w ≤ w → Vsum c w = 0) ∧
  (∀ c w : ℝ, 0 ≤ Vsum c w) ∧
  Vsum (-2) (-(Real.log 7 / 2)) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7

end Band
