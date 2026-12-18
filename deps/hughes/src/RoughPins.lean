import RoughDefs

/-!
# Pins for Rough (the paper, Lemma lem:rough, lines 551-569)

Closed propositions on the frozen definitions of `RoughDefs` (namespace `Rough`) and `MsDefs` (namespace `ArcsMS`),
written in the fresh namespace `RoughPins`. No new shared definitions and no proofs. Each proposition is frozen as its
own node. `U = x ^ (1 / 5 : ℝ)` and `Z = Rough.Zc x κ = exp ((log x) ^ (1 - κ))`, exactly as they occur in
`Rough.Dsum` and `Rough.Esum`.

* `RZOne`: `R_Z(1) = 1` for every real `Z`.
* `RZZero`: `R_Z(d) = 0` when a prime `p ≤ Z` divides `d ≠ 0`; and `R_Z(0) = 1` for every `Z` (the empty set of prime
 factors of `0`), which is why `d ≠ 0` is a hypothesis of the first part.
* `SmallU`: when `U ≤ Z` only `d = 1` survives: `Dsum x κ N = 1` for `x ≥ 1`, and `Esum x κ N = 0` for every `x`;
 no hypothesis on `κ` or `N` (`Nat.Coprime 1 N` holds for every `N`, `0` included). The third part shows that
 `1 ≤ x` cannot be dropped: at `x = 0` one has `U = 0 ≤ Z` and `Dsum 0 κ N = 0`.
* `CZPins`: `cZ Z = 1` for every real `Z < 2`, and `cZ 2 = 2`.
* `VPtoPNT`: `MuVP → ArcsMS.MuPNT`.
* `NonVac`: for every `κ > 0` (so for `0 < κ < 1/2` of `RoughBody` and `0 < κ < 1` of `RoughABody`) there is `x1`
 with `Z < U` for every `x ≥ x1`; and, in the form that shows the sums are not the single term `d = 1`, there is
 `x1` such that for every `x ≥ x1` some prime `p` has `Z < p ≤ U`. The last part shows that `0 < κ` cannot be
 dropped: for `κ ≤ 0` and `x ≥ e`, `U ≤ Z`.
-/

namespace RoughPins

/-- `ArcsMS.RZ Z 1 = 1` for every real `Z`. -/
def RZOne : Prop :=
  ∀ Z : ℝ, ArcsMS.RZ Z 1 = 1

/-- `ArcsMS.RZ Z d = 0` when some prime `p ≤ Z` divides `d ≠ 0`; and `ArcsMS.RZ Z 0 = 1` for every `Z`. -/
def RZZero : Prop :=
  (∀ (Z : ℝ) (d p : ℕ), d ≠ 0 → p.Prime → p ∣ d → (p : ℝ) ≤ Z → ArcsMS.RZ Z d = 0) ∧
  (∀ Z : ℝ, ArcsMS.RZ Z 0 = 1)

/-- Only `d = 1` survives when `x ^ (1/5) ≤ Zc x κ`. -/
def SmallU : Prop :=
  (∀ (x κ : ℝ) (N : ℕ), 1 ≤ x → x ^ (1 / 5 : ℝ) ≤ Rough.Zc x κ → Rough.Dsum x κ N = 1) ∧
  (∀ (x κ : ℝ) (N : ℕ), x ^ (1 / 5 : ℝ) ≤ Rough.Zc x κ → Rough.Esum x κ N = 0) ∧
  (∀ (κ : ℝ) (N : ℕ), (0 : ℝ) ^ (1 / 5 : ℝ) ≤ Rough.Zc 0 κ ∧ Rough.Dsum 0 κ N = 0)

/-- `cZ Z = 1` for `Z < 2`, and `cZ 2 = 2`. -/
def CZPins : Prop :=
  (∀ Z : ℝ, Z < 2 → Rough.cZ Z = 1) ∧ Rough.cZ 2 = 2

/-- The classical prime number theorem for `μ` implies the power-of-log form. -/
def VPtoPNT : Prop :=
  Rough.MuVP → ArcsMS.MuPNT

/-- Non-vacuity: `Z < U` eventually, a prime in `(Z, U]` eventually, for every `κ > 0`; and `U ≤ Z` for `κ ≤ 0`,
`x ≥ e`. -/
def NonVac : Prop :=
  (∀ κ : ℝ, 0 < κ → ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → Rough.Zc x κ < x ^ (1 / 5 : ℝ)) ∧
  (∀ κ : ℝ, 0 < κ → ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∃ p : ℕ, p.Prime ∧ Rough.Zc x κ < (p : ℝ) ∧ (p : ℝ) ≤ x ^ (1 / 5 : ℝ)) ∧
  (∀ κ x : ℝ, κ ≤ 0 → Real.exp 1 ≤ x → x ^ (1 / 5 : ℝ) ≤ Rough.Zc x κ)

end RoughPins
