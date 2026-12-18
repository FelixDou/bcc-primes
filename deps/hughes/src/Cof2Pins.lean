import Cof2Defs

/-!
# Pins for Cofactor2 (the paper line 61, the model `Λ_w`; lines 240-243). Statements only; no proofs.

Imports the frozen `Cof2Defs` (namespace `Cof2`) by name, and through it `CofDefs`, `RoughDefs` (`Rough.cZ`) and
`MsDefs` (`ArcsMS.RZ`). Closed `Prop`s only: no new shared definition, no proof. Every name below is frozen or
Mathlib's: `Cof2.Lw w n = Rough.cZ w * ArcsMS.RZ w n`, `Rough.cZ Z = ∏_{p ∈ (Icc 1 ⌊Z⌋₊).filter Prime} p/(p-1)`,
`ArcsMS.RZ Z d = 1` if every `p ∈ d.primeFactors` has `Z < p`, else `0`; `ArithmeticFunction.vonMangoldt` (`ℝ`).

* `Lw21` : `Λ_2(1) = 2`.
* `Lw35` : `Λ_3(5) = 3`.
* `Lw36` : `Λ_3(6) = 0`.
* `LwNonneg` : `0 ≤ Λ_w(n)` for every real `w` and natural `n`.
* `LwRough` : for `n ≥ 1` and every real `w`: `Λ_w(n) = cZ(w)` if `n` has no prime factor `≤ w`, and conversely;
 `Λ_w(n) = 0` if some prime `p ≤ w` divides `n`; `cZ(w) ≥ 1`, so the two cases differ. At `n = 0`:
 `Λ_w(0) = cZ(w)` for every `w` (Mathlib's `Nat.primeFactors 0 = ∅`), although for `w ≥ 2` the prime `2 ≤ w`
 divides `0`; so the range `n ≥ 1` cannot be dropped. For `w < 2` (below the paper's range `w ≥ 2`):
 `cZ(w) = 1` and `Λ_w(n) = 1` for every `n`.
* `LwSum5` : at `w = 5`, the sum over `n ∈ Icc 1 30` written out: `Λ_5(n) = 15/4` for
 `n ∈ {1, 7, 11, 13, 17, 19, 23, 29}` and `0` for the other `n ∈ [1, 30]`; the sum is `30`.
* `DefsPins` : readings of `Cof2Defs` and of the `RoughDefs` / `MsDefs` definitions it uses that the six pins
 above leave open: `cZ` and `Λ_w` at non-integer `w` (the floor in `cZ`; a ceiling there passes all six pins);
 the strict inequality of `RZ` at `p = w`; a fourth prime in `cZ`; and the summation range `x < n ≤ 2x` of
 `Cof2.Cof2Body` at a non-integer `x` together with `Λ` (von Mangoldt, prime powers included) minus the model:
 at `x = 23/2`, `w = 3`, `∑_{⌊x⌋₊ < n ≤ ⌊2x⌋₊} (Λ(n) - Λ_3(n)) = log 2 + log 13 + log 17 + log 19 + log 23 - 12`.
-/

namespace Cof2Pins

open Finset

/-- `Λ_2(1) = 2`. -/
def Lw21 : Prop := Cof2.Lw 2 1 = 2

/-- `Λ_3(5) = 3`. -/
def Lw35 : Prop := Cof2.Lw 3 5 = 3

/-- `Λ_3(6) = 0`. -/
def Lw36 : Prop := Cof2.Lw 3 6 = 0

/-- `Λ_w(n) ≥ 0` for every real `w` and every natural `n`. -/
def LwNonneg : Prop := ∀ (w : ℝ) (n : ℕ), 0 ≤ Cof2.Lw w n

/-- For `n ≥ 1`: `Λ_w(n) = cZ(w)` exactly when `n` has no prime factor `≤ w` (both directions), and `Λ_w(n) = 0`
otherwise; `cZ(w) ≥ 1`. The value at `n = 0`, where the equivalence fails for `w ≥ 2`, and the case `w < 2`. -/
def LwRough : Prop :=
  (∀ (w : ℝ) (n : ℕ), 1 ≤ n → (∀ p : ℕ, p.Prime → p ∣ n → w < (p : ℝ)) → Cof2.Lw w n = Rough.cZ w) ∧
  (∀ (w : ℝ) (n : ℕ), 1 ≤ n → Cof2.Lw w n = Rough.cZ w → ∀ p : ℕ, p.Prime → p ∣ n → w < (p : ℝ)) ∧
  (∀ (w : ℝ) (n : ℕ), 1 ≤ n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℝ) ≤ w) → Cof2.Lw w n = 0) ∧
  (∀ w : ℝ, 1 ≤ Rough.cZ w) ∧
  (∀ w : ℝ, Cof2.Lw w 0 = Rough.cZ w) ∧
  (∀ w : ℝ, 2 ≤ w → ¬ ∀ p : ℕ, p.Prime → p ∣ 0 → w < (p : ℝ)) ∧
  (∀ (w : ℝ) (n : ℕ), w < 2 → Rough.cZ w = 1 ∧ Cof2.Lw w n = 1)

/-- At `w = 5` on `n ∈ [1, 30]`: `Λ_5(n) = 15/4` on the eight `n` coprime to `30`, `0` elsewhere; the sum is `30`. -/
def LwSum5 : Prop :=
  (∀ n ∈ Icc 1 30,
    Cof2.Lw 5 n = if n ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) then 15 / 4 else 0) ∧
  ∑ n ∈ Icc 1 30, Cof2.Lw 5 n = 30

/-- Readings that the six pins above leave open: `cZ`, `Λ_w` at non-integer `w`, the strict inequality of `RZ`
at `p = w`, a fourth prime in `cZ`, and the range `x < n ≤ 2x` and `Λ` of `Cof2.Cof2Body` at `x = 23/2`. -/
def DefsPins : Prop :=
  Rough.cZ (5 / 2) = 2 ∧ Rough.cZ (49 / 10) = 3 ∧ Rough.cZ 7 = 35 / 8 ∧
  Cof2.Lw (5 / 2) 3 = 2 ∧ Cof2.Lw (49 / 10) 5 = 3 ∧ Cof2.Lw 5 5 = 0 ∧ Cof2.Lw 7 121 = 35 / 8 ∧
  (∀ x : ℝ, x = 23 / 2 → Ioc ⌊x⌋₊ ⌊2 * x⌋₊ = Icc 12 23) ∧
  (∀ x w : ℝ, x = 23 / 2 → w = 3 →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ) =
      Real.log 2 + Real.log 13 + Real.log 17 + Real.log 19 + Real.log 23 - 12)

end Cof2Pins
