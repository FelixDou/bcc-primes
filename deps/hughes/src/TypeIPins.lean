import TypeIDefs

/-!
# Pins for TypeI (the paper sec:typeI, lines 511-549; (eq:bilinear), lines 235-238)

Imports the frozen `TypeIDefs` by name. Fresh namespace `TypeIPins`. Statements only; no proofs.

* `GoalPins` : the pins of step 2 of the stage goal, in its order.
* `ReadPins` : pins added to fix readings of the three targets: the ranges `Icc 1 ⌊t⌋₊` (ApBody, TLeft, Vr)
 and `range ⌊t⌋₊` (LsBody, TMain), including `cA x < 1`; the coercion of `ν : ℤ` into `ZMod r` and the
 conjugate in `TMain`; `Fb` on one band of two primes and on two bands of one prime; conductors at the
 levels 2, 3 and 6 (an imprimitive non-principal character); `τ_k(1)`, `τ_3(4)`; two real powers.
* `Pins := GoalPins ∧ ReadPins`.
-/

namespace TypeIPins

open Dirty TypeI Finset

/-- The pins of step 2 of the stage goal, in its order. -/
def GoalPins : Prop :=
  (∀ n : ℕ, 1 ≤ n → TypeI.tau 1 n = 1) ∧
  (∀ n : ℕ, 1 ≤ n → TypeI.tau 2 n = n.divisors.card) ∧
  (∀ k : ℕ, TypeI.tau k 0 = 0) ∧
  (∀ (j : ℕ) (χ : DirichletCharacter ℂ (j + 1)), χ.IsPrimitive ↔ χ.conductor = j + 1) ∧
  (∀ j : ℕ, (1 : DirichletCharacter ℂ (j + 1)).conductor = 1) ∧
  (∀ ψ : DirichletCharacter ℂ 1, ψ = 1 ∧ ψ.IsPrimitive ∧
      (∀ N : ℕ, ψ (N : ZMod 1) = 1) ∧ (∀ ν : ℤ, ψ (ν : ZMod 1) = 1)) ∧
  (∀ (X : Data) (p : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ), X.K = 1 → p.Prime →
      (∀ i : Fin X.K, X.band i = {p}) →
      TypeI.Fb X ξ γ N = if p ∣ N then ξ p * γ (N / p) else 0) ∧
  (∀ (X : Data) (x θ f : ℝ), TypeI.Bands X x θ f → Function.Injective (TypeI.av (X := X))) ∧
  (∀ Q N : ℕ, 1 ≤ Q → TypeI.Vr Q (fun y => if y = 1 then 1 else 0) 1 N = 1)

/-- Pins added to fix readings of the targets. -/
def ReadPins : Prop :=
  (∀ (t : ℝ) (y : ℕ), y ∈ Icc 1 ⌊t⌋₊ ↔ 1 ≤ y ∧ (y : ℝ) ≤ t) ∧
  (∀ t : ℝ, t < 1 → Icc 1 ⌊t⌋₊ = ∅) ∧
  (∀ (t : ℝ) (j : ℕ), j ∈ range ⌊t⌋₊ ↔ (j : ℝ) + 1 ≤ t) ∧
  (∀ (r : ℕ) (ψ : DirichletCharacter ℂ r) (ν : ℤ) (N : ℕ),
      (N : ℤ) ≡ ν [ZMOD (r : ℤ)] → ψ (ν : ZMod r) = ψ (N : ZMod r)) ∧
  ((-1 : ℤ) : ZMod 4) = 3 ∧
  (∀ (j : ℕ) (ψ : DirichletCharacter ℂ (j + 1)) (ν : ℤ), Int.gcd ν (j + 1) = 1 →
      (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) * ψ (ν : ZMod (j + 1)) = 1) ∧
  (∀ (X : Data) (p q : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ), X.K = 1 → p.Prime → q.Prime → p ≠ q →
      (∀ i : Fin X.K, X.band i = {p, q}) →
      TypeI.Fb X ξ γ N =
        (if p ∣ N then ξ p * γ (N / p) else 0) + (if q ∣ N then ξ q * γ (N / q) else 0)) ∧
  (∀ (X : Data) (p q : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ), X.K = 2 → p.Prime → q.Prime →
      (∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {p} else {q}) →
      TypeI.Fb X ξ γ N = if p * q ∣ N then ξ (p * q) * γ (N / (p * q)) else 0) ∧
  (∀ χ : DirichletCharacter ℂ 2, χ.conductor = 1) ∧
  (∃ χ : DirichletCharacter ℂ 3, χ ≠ 1) ∧
  (∀ χ : DirichletCharacter ℂ 3, χ ≠ 1 → χ.conductor = 3 ∧
      (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).conductor = 3 ∧
      ¬ (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).IsPrimitive) ∧
  (∀ k : ℕ, TypeI.tau k 1 = 1) ∧ TypeI.tau 3 4 = 6 ∧
  (∀ (t : ℝ) (k : ℕ), t ^ (k : ℝ) = t ^ k) ∧
  (∀ f : ℝ, 0 < f → f ^ (-(1 / 2 : ℝ)) = (Real.sqrt f)⁻¹)

/-- The pins: the list of the stage goal and the reading pins. -/
def Pins : Prop := GoalPins ∧ ReadPins

end TypeIPins
