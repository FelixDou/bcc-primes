import RegDefs

/-!
Finite Fourier compression for the paper 759-763.

RegDefs.lean is copied byte for byte from the closed Dirty stage:
cb2fcd4ea9c8d8120546fe2bd0b17f945d3266b68007031bb642064bdd46dc45.
The body of `e` is identical to BoxB3.e in frozen BoxB3.lean
5743648514bb3ed3f87957fccef1a3b7d54e15fa1625b91323a841f100812cd3.
Thus the two characters are definitionally equal when both modules are imported.

Statements and definitions only. No assertion here is a theorem.
The bound is explicitly nonnegative, including when S or the index type is empty.
Continuity is required only on the measurable integration set S.
All integrals use Lebesgue measure on the real line, without an extra normalizer.
-/

namespace CleanC2

open MeasureTheory Set
open scoped BigOperators

/-- `e(x) = exp(2 pi i x)`, with exactly the body of BoxB3.e. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Row frequency b, column frequency a: the sign is a - b. -/
noncomputable def phase (b a : ℤ) (θ : ℝ) : ℂ :=
  e (θ * ((a - b : ℤ) : ℝ))

/-- Finite compression of the Fourier multiplier 1_S F on R times W. -/
noncomputable def E {R : Type} (W : Finset ℤ) (S : Set ℝ)
    (F : ℝ → Matrix R R ℂ) : Matrix (R × W) (R × W) ℂ :=
  fun kb la => ∫ θ in S, F θ kb.1 la.1 * phase (kb.2 : ℤ) (la.2 : ℤ) θ

/-- A constant scalar identity and two distinct integer frequencies for normalization pins. -/
def oneFamily : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ _ => 1

def twoFreqs : Finset ℤ := {0, 1}

/-- Concrete normalization and sign pins; empty sets and zero families give the zero matrix.
The two-frequency identity pins off-diagonal orthogonality and unit total mass. -/
def DefsPins : Prop :=
  e 0 = 1 ∧ e (1 / 4) = Complex.I ∧ e (-1 / 4) = -Complex.I ∧
  phase 0 1 (1 / 4) = Complex.I ∧ phase 1 0 (1 / 4) = -Complex.I ∧
  (∀ (R : Type) (W : Finset ℤ) (F : ℝ → Matrix R R ℂ),
    E W ∅ F = 0) ∧
  (∀ (R : Type) (W : Finset ℤ) (S : Set ℝ),
    E W S (fun _ => (0 : Matrix R R ℂ)) = 0) ∧
  E twoFreqs (Ico 0 1) oneFamily =
    (1 : Matrix (Fin 1 × twoFreqs) (Fin 1 × twoFreqs) ℂ) ∧
  ¬ Reg.IsBound (0 : Matrix (Fin 1) (Fin 1) ℂ) (-1) ∧
  ¬ Reg.IsBound (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 / 2)

/-- The finite diagonalization bound. No nonemptiness hypothesis on R, W or S.
Entrywise continuity on S and the pointwise norm bound ensure integrability there. -/
def C2Bound : Prop :=
  ∀ (R : Type) [Fintype R] (W : Finset ℤ) (S : Set ℝ)
    (F : ℝ → Matrix R R ℂ) (M : ℝ),
    0 ≤ M →
    MeasurableSet S →
    S ⊆ Icc 0 1 →
    (∀ k l : R, ContinuousOn (fun θ : ℝ => F θ k l) S) →
    (∀ θ ∈ S, Reg.IsBound (F θ) M) →
    Reg.IsBound (E W S F) M

/-- C2 includes the closed pins specifying its character and compression. -/
def C2 : Prop := DefsPins ∧ C2Bound

/-- Explicit non-vacuity uses the single frequency 0 and the constant scalar identity. -/
def oneFreq : Finset ℤ := {0}

def C2NonVac : Prop :=
  (0 : ℝ) ≤ 1 ∧
  MeasurableSet (Ico (0 : ℝ) 1) ∧
  Ico (0 : ℝ) 1 ⊆ Icc 0 1 ∧
  (∀ k l : Fin 1, ContinuousOn (fun θ : ℝ => oneFamily θ k l) (Ico 0 1)) ∧
  (∀ θ ∈ Ico (0 : ℝ) 1, Reg.IsBound (oneFamily θ) 1) ∧
  volume (Ico (0 : ℝ) 1) = 1 ∧
  0 < volume (Ico (0 : ℝ) 1) ∧
  E oneFreq (Ico 0 1) oneFamily =
    (1 : Matrix (Fin 1 × oneFreq) (Fin 1 × oneFreq) ℂ) ∧
  E oneFreq (Ico 0 1) oneFamily ≠ 0

end CleanC2
