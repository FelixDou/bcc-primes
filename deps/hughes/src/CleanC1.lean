import BoxB3

/-!
# C1: the Fourier core of the paper, lines 763–769

Only definitions and two closed statements. The imports are byte-identical to the
closed Box files: BoxB3 5743648514bb3ed3..., RegDefs cb2fcd4ea9c8d812....
`BoxB3.NormBound` is a named hypothesis, not a newly assumed analytic estimate.

All real powers below are `Real.rpow`. The constant is fixed before all data and
depends only on Cb, G0, G1. Positivity of those three numbers is not added as a
hypothesis: Cb > 0 and G0,G1 >= 0 follow from `Hyp`.

Every division uses Lean's total field division. In `Hyp`, Y >= 1; the rational
approximation denominators k are >= 1; the tail parameter V is > 0. Thus none of
these denominators can vanish in the asserted bound. Outside these hypotheses,
division by zero is zero, including the argument of psi in `kernel` when Y = 0.
The zero conventions and representative values are conclusions in `C1`.
-/

open MeasureTheory

namespace CleanC1

/-- Chosen before the data Y,L,A0,A1,A2,theta,psi,g. -/
noncomputable def C1const (Cb G0 G1 : ℝ) : ℝ :=
  160 * (Cb + 1) * G0 + 18 * Cb * G1

/-- Integer determinant, with the paper's row/column orientation. -/
def det (k l : ℤ × ℤ) : ℤ := k.1 * l.2 - k.2 * l.1

/-- The actual integer rectangle, including its boundary. -/
abbrev R (A1 A2 : ℝ) := (BoxB3.symBox A1) × (BoxB3.symBox A2)

/-- The kernel before restriction to the finite rectangle. -/
noncomputable def kernel (Y theta : ℝ) (psi : ℝ → ℝ) (k l : ℤ × ℤ) : ℂ :=
  (psi ((det k l : ℝ) / Y) : ℂ) * BoxB3.e (theta * (det k l : ℝ))

/-- The matrix whose Euclidean operator norm is to be bounded. -/
noncomputable def W (Y theta A1 A2 : ℝ) (psi : ℝ → ℝ) :
    Matrix (R A1 A2) (R A1 A2) ℂ :=
  fun k l => kernel Y theta psi ((k.1 : ℤ), (k.2 : ℤ)) ((l.1 : ℤ), (l.2 : ℤ))

/-- Outside M1, with every reduced rational of the stated denominator range. -/
def Outside (L A0 Y theta : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.rpow L A0 →
    ∀ h : ℤ, Int.gcd h (k : ℤ) = 1 →
      2 * Real.rpow L A0 / Y < BoxB3.dZ (theta - (h : ℝ) / (k : ℝ))

/-- The representation and its two quantitative integrability bounds.
The tail is a Lebesgue set integral over the strict inequality |v| > V. -/
def FourierHyp (psi : ℝ → ℝ) (g : ℝ → ℂ) (G0 G1 : ℝ) : Prop :=
  Integrable g ∧
  (∀ s : ℝ, (psi s : ℂ) = ∫ v : ℝ, g v * BoxB3.e (v * s)) ∧
  (∫ v : ℝ, ‖g v‖) ≤ G0 ∧
  (∀ V : ℝ, 0 < V → (∫ v in {v : ℝ | V < |v|}, ‖g v‖) ≤ G1 / V)

/-- All the data hypotheses of C1, with no operator-bound hypothesis hidden here. -/
def Hyp (Cb G0 G1 Y L A0 A1 A2 theta : ℝ) (psi : ℝ → ℝ) (g : ℝ → ℂ) : Prop :=
  1 ≤ Y ∧ 1 ≤ L ∧ 0 < A0 ∧ 1 ≤ A1 ∧ 1 ≤ A2 ∧
  A1 * A2 ≤ Cb * Y ∧
  A1 ≤ Cb * Real.rpow Y (4 / 5 : ℝ) ∧
  A2 ≤ Cb * Real.rpow Y (4 / 5 : ℝ) ∧
  Outside L A0 Y theta ∧ FourierHyp psi g G0 G1

/-- The requested decay factor, with the exact exponent -1/10. -/
noncomputable def decay (Y L A0 : ℝ) : ℝ :=
  Real.rpow L (-A0) * Real.log (2 * Y) +
    Real.rpow Y (-(1 / 10 : ℝ)) * Real.log (2 * Y)

/-- C1, including closed pins and the tensor identity linking the reused Vmat.
The bound is conditional only on the previously closed BoxB3.NormBound and Hyp.
Pins are conclusions, never assumptions. -/
def C1 : Prop :=
  (C1const 1 2 2 = 676 ∧ C1const 0 0 0 = 0 ∧ C1const (1 / 2) 2 2 = 498 ∧
    det (1, 0) (0, 1) = 1 ∧ det (0, 1) (1, 0) = -1 ∧ det (0, 0) (1, 1) = 0 ∧
    Fintype.card (R 1 1) = 9 ∧ Fintype.card (R 0 0) = 1 ∧
    (∀ x : ℝ, x / 0 = 0 ∧ x * (0 : ℝ)⁻¹ = 0) ∧
    (∀ (theta : ℝ) (psi : ℝ → ℝ) (k l : ℤ × ℤ),
      kernel 0 theta psi k l = (psi 0 : ℂ) * BoxB3.e (theta * (det k l : ℝ))) ∧
    (∀ L A0 : ℝ, decay 0 L A0 = 0) ∧ decay 1 1 1 = 2 * Real.log 2 ∧
    Outside 1 1 8 (1 / 2) ∧ ¬ Outside 1 1 4 (1 / 2) ∧
    (∀ (xi A1 A2 : ℝ) (k l : R A1 A2),
      BoxB3.e (xi * (det ((k.1 : ℤ), (k.2 : ℤ)) ((l.1 : ℤ), (l.2 : ℤ)) : ℝ)) =
        BoxB3.Vmat xi A1 A2 k.1 l.2 * star (BoxB3.Vmat xi A1 A2 l.1 k.2))) ∧
  (BoxB3.NormBound →
    ∀ (Cb G0 G1 : ℝ) (Y L A0 A1 A2 theta : ℝ) (psi : ℝ → ℝ) (g : ℝ → ℂ),
      Hyp Cb G0 G1 Y L A0 A1 A2 theta psi g →
      Reg.IsBound (W Y theta A1 A2 psi) (C1const Cb G0 G1 * Y * decay Y L A0))

/-- An explicit integrable, real, even function, valued in C. -/
noncomputable def gExample (v : ℝ) : ℂ :=
  if |v| ≤ 1 then 1 else 0

/-- The real part is definitionally real; FourierHyp still requires proving that
the full complex integral equals this real part, i.e. its imaginary part is zero. -/
noncomputable def psiExample (s : ℝ) : ℝ :=
  (∫ v : ℝ, gExample v * BoxB3.e (v * s)).re

/-- All data hypotheses at an explicit instance; the named BoxB3 theorem is
already closed in its source stage. This statement has no hypotheses.
The example need not be compactly supported in s: C1 does not require that. -/
def C1NonVac : Prop :=
  gExample 0 = 1 ∧ gExample 1 = 1 ∧ gExample (-1) = 1 ∧ gExample 2 = 0 ∧
  (∀ s : ℝ, (∫ v : ℝ, gExample v * BoxB3.e (v * s)).im = 0) ∧
  Hyp 1 2 2 8 1 1 1 1 (1 / 2) psiExample gExample ∧
  psiExample 0 = 2 ∧ (∃ s : ℝ, psiExample s ≠ 0) ∧
  (∀ k : R 1 1, W 8 (1 / 2) 1 1 psiExample k k = 2) ∧
  (∃ k l : R 1 1, W 8 (1 / 2) 1 1 psiExample k l ≠ 0)

end CleanC1
