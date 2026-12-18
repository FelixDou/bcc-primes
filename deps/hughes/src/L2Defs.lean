import Mathlib

/-!
Frozen generic 2D lattice box for B1 of Box (the paper 753), Mathlib only.
Lattice Lam(Y,a) = {(l/Y, h + l*a) : l h : ℤ}, parametrized by v = (l,h) : ℤ × ℤ.
* `Q Y a v` is the squared EUCLIDEAN length and `len Y a v = sqrt (Q Y a v)`; `len` has the
 same body as `Box.latticeLength` (BoxDefs), so the two agree by `rfl`.
* `det z w = z.1*w.2 - z.2*w.1` has the same body as `Count.det` (CountDefs).
* `Test Y a` is the body of `Box.FirstTest` with alpha = a, and `Dirty.dZ x = |x - round x|`
 unfolded; FirstTest X z D Y gives Test Y (Box.alpha X z D) after `mul_assoc`.
This file contains definitions and statements only, no proofs.
-/

namespace L2

noncomputable def Q (Y a : ℝ) (v : ℤ × ℤ) : ℝ :=
  ((v.1 : ℝ) / Y) ^ 2 + ((v.2 : ℝ) + (v.1 : ℝ) * a) ^ 2

noncomputable def len (Y a : ℝ) (v : ℤ × ℤ) : ℝ := Real.sqrt (Q Y a v)

def det (z w : ℤ × ℤ) : ℤ := z.1 * w.2 - z.2 * w.1

def Test (Y a : ℝ) : Prop :=
  ∀ ell : ℕ, 1 ≤ ell → (ell : ℝ) ≤ Y ^ (0.2 : ℝ) →
    Y ^ (-0.7 : ℝ) < |(ell : ℝ) * a - round ((ell : ℝ) * a)|

/-- Closed pins: Euclidean (not sup) length, coordinate order, determinant orientation,
and the test rejecting a = 0. -/
def Pins : Prop :=
  len 1 0 (3, 4) = 5 ∧ len 1024 ((1 : ℝ) / 5) (5, -1) = (5 : ℝ) / 1024 ∧
  det (1, 0) (0, 1) = 1 ∧ det (1, 1) (2, 1) = -1 ∧ ¬ Test 1024 0

/-- (G1) attained shortest vector with Y^-0.8 <= lambda <= 2 Y^-1/2 under the test;
(G2+G3) one unimodular basis (b1,b2) and half-widths A, A' >= 1, chosen before v, with
A*A' <= 4(Ct+16)^2 Y and A, A' <= 4(Ct+16)^2 Y^0.8, such that every parameter v in the
strip |l| <= Ct*Y, |h + l*a| <= 16 is k1*b1 + k2*b2 with |k1| <= A and |k2| <= A'. -/
def Box2D : Prop :=
  ∀ (Y a Ct : ℝ), 1 ≤ Y → 0 ≤ Ct → Test Y a →
    (∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ (∀ u : ℤ × ℤ, u ≠ (0, 0) → len Y a v ≤ len Y a u) ∧
        Y ^ (-0.8 : ℝ) ≤ len Y a v ∧ len Y a v ≤ 2 * Y ^ (-(1 / 2 : ℝ))) ∧
    ∃ (b1 b2 : ℤ × ℤ) (A A' : ℝ), det b1 b2 = 1 ∧ 1 ≤ A ∧ 1 ≤ A' ∧
      A * A' ≤ 4 * (Ct + 16) ^ 2 * Y ∧
      A ≤ 4 * (Ct + 16) ^ 2 * Y ^ (0.8 : ℝ) ∧ A' ≤ 4 * (Ct + 16) ^ 2 * Y ^ (0.8 : ℝ) ∧
      ∀ v : ℤ × ℤ, |(v.1 : ℝ)| ≤ Ct * Y → |(v.2 : ℝ) + (v.1 : ℝ) * a| ≤ 16 →
        ∃ k1 k2 : ℤ, v = (k1 * b1.1 + k2 * b2.1, k1 * b1.2 + k2 * b2.2) ∧
          |(k1 : ℝ)| ≤ A ∧ |(k2 : ℝ)| ≤ A'

def Main : Prop := Pins ∧ Box2D

end L2
