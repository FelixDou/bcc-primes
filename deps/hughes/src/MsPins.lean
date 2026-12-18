import MsTargets

/-!
# Pins and non-vacuity statements of Mellin (the paper lines 847-879). Statements only.

* `Pins` (stage step 2): the decimal literals of `KhaleZF` and `FordHurwitz`, the Hurwitz zeta function at
 `u = 1/2`, `s = 2` and at `u = 1`, `ZMod.toAddCircle` and Mathlib's `ZMod.LFunction` (the definition behind
 `DirichletCharacter.LFunction`), the value of `χ` off the units, `RZ`, and the interval sums of `MsttBody` and
 `MellinBody`.
* `KhaleOne` (non-vacuity of `KhaleZF`): its conclusion for `σ ≥ 1`, and the positivity of its denominator, so
 that `σ ≥ 1` lies inside its region.
* `FordHOne` (non-vacuity of `FordHurwitz`): its inequality at `σ = 1` for `0 < u ≤ 1`, `3 ≤ t ≤ e^1000`.

No Lean check of the named inputs `KhaleZF`, `FordHurwitz`, `SWIK`, `MuPNT` themselves exists.
-/

namespace ArcsMSPins

open ArcsMS Complex Finset

/-- Pins (stage step 2). -/
def Pins : Prop :=
  ((10.5 : ℝ) = 21 / 2 ∧ (61.5 : ℝ) = 123 / 2 ∧ (76.2 : ℝ) = 381 / 5 ∧ (4.45 : ℝ) = 89 / 20) ∧
  (KhaleZF ↔ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → ∀ σ t : ℝ, 10 ≤ |t| →
    1 - 1 / ((21 / 2 : ℝ) * Real.log q + (123 / 2 : ℝ) * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) ≤ σ →
    DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0) ∧
  (FordHurwitz ↔ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      (381 / 5 : ℝ) * t ^ ((89 / 20 : ℝ) * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)) ∧
  HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 2 = (Real.pi : ℂ) ^ 2 / 2 ∧
  (∀ s : ℂ, HurwitzZeta.hurwitzZeta ((1 : ℝ) : UnitAddCircle) s = riemannZeta s) ∧
  (∀ (q : ℕ) [NeZero q] (j : ZMod q),
    ZMod.toAddCircle j = (((j.val : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) ∧
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    DirichletCharacter.LFunction χ s =
      (q : ℂ) ^ (-s) * ∑ j : ZMod q, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s) ∧
  (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ), 1 < Nat.gcd n q → χ n = 0) ∧
  (∀ Z : ℝ, RZ Z 1 = 1) ∧ RZ 2 6 = 0 ∧ RZ 2 15 = 1 ∧
  (∀ a b : ℝ, 0 < a → ∀ l : ℕ, l ∈ Icc ⌈a⌉₊ ⌊b⌋₊ ↔ a ≤ (l : ℝ) ∧ (l : ℝ) ≤ b) ∧
  (∀ (m q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
    ∑ l ∈ Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊,
        ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l / (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) ∧
  (∀ (m : ℕ) (x κ : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
    ∑ d ∈ Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (RZ (Real.exp (Real.log x ^ (1 - κ))) d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I) =
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        (RZ (Real.exp (Real.log x ^ (1 - κ))) m : ℂ) * χ m * (m : ℂ) ^ ((t : ℂ) * I))

/-- KhaleOne (non-vacuity of `KhaleZF`): the conclusion of `KhaleZF` for `σ ≥ 1`, and the denominator of
`KhaleZF` is positive for `q ≥ 3`, `|t| ≥ 10`, so that its threshold is below `1`. -/
def KhaleOne : Prop :=
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → ∀ σ t : ℝ, 10 ≤ |t| → 1 ≤ σ →
    DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0) ∧
  (∀ q : ℕ, 3 ≤ q → ∀ t : ℝ, 10 ≤ |t| →
    0 < 10.5 * Real.log q + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) * Real.log (Real.log |t|) ^ (1 / 3 : ℝ))

/-- FordHOne (non-vacuity of `FordHurwitz`): the inequality of `FordHurwitz` at `σ = 1`, verbatim with `σ := 1`,
for `0 < u ≤ 1` and `3 ≤ t ≤ e^1000`. -/
def FordHOne : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ t : ℝ, 3 ≤ t → t ≤ Real.exp 1000 →
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) (((1 : ℝ) : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-(((1 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      76.2 * t ^ (4.45 * (1 - (1 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)

end ArcsMSPins
