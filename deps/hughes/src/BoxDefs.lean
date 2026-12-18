import DirtyDefs

/-!
Frozen definitions for B1 (the paper lines 650, 655, 749-756).
The four imported stage files are byte-identical to Dirty.
Integer lattice parameters are ordered (ell,h). Integer position and box
coordinates retain Count.Vec's order (first coordinate,second coordinate).
Euclidean length is written explicitly, avoiding the product sup norm.
This file contains definitions and closed pin statements, not their proofs.
-/

namespace Box

abbrev Mat : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- Matrix multiplication on the paper's integer-vector carrier. -/
def act (B : Mat) (k : Count.Vec) : Count.Vec :=
  (B 0 0 * k.1 + B 0 1 * k.2, B 1 0 * k.1 + B 1 1 * k.2)

/-- The real alpha in line 753, using the chosen real lift, not a quotient. -/
noncomputable def alpha (X : Dirty.Data) (z : X.Zz.Pos) (D : ℕ) : ℝ :=
  (D : ℝ) * Count.r_z X.W z

/-- Exactly the clause of Dirty.Test1 for one fixed omission product D. -/
def FirstTest (X : Dirty.Data) (z : X.Zz.Pos) (D : ℕ) (Y : ℝ) : Prop :=
  ∀ ell : ℕ, 1 ≤ ell → (ell : ℝ) ≤ Y ^ (0.2 : ℝ) →
    Y ^ (-0.7 : ℝ) < Dirty.dZ ((ell : ℝ) * D * Count.r_z X.W z)

/-- The lattice parametrization; v.1 is ell and v.2 is h. -/
noncomputable def latticePoint (Y a : ℝ) (v : Count.Vec) : ℝ × ℝ :=
  ((v.1 : ℝ) / Y, (v.2 : ℝ) + (v.1 : ℝ) * a)

/-- Euclidean length of the lattice vector, NOT the norm on the product type. -/
noncomputable def latticeLength (Y a : ℝ) (v : Count.Vec) : ℝ :=
  Real.sqrt ((latticePoint Y a v).1 ^ 2 + (latticePoint Y a v).2 ^ 2)

/-- An attained shortest nonzero vector, with both bounds from line 753. -/
def LatticeFacts (Y a : ℝ) : Prop :=
  ∃ v : Count.Vec, v ≠ (0, 0) ∧
    (∀ u : Count.Vec, u ≠ (0, 0) → latticeLength Y a v ≤ latticeLength Y a u) ∧
    Y ^ (-0.8 : ℝ) ≤ latticeLength Y a v ∧
    latticeLength Y a v ≤ 2 * Y ^ (-(1 / 2 : ℝ))

/-- An explicit constant uniform in every datum except the support constant Ct. -/
noncomputable def boxConstant (Ct : ℝ) : ℝ := 4 * (Ct + 16) ^ 2

/-- The position set to be covered. Division is integer division, and its
divisibility precondition is included. The absolute value is then real. -/
def InStrip (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (Y Ct : ℝ)
    (z : Count.Vec) : Prop :=
  z ∈ X.Zz.points ∧ (D : ℤ) ∣ Count.det zStar.val z ∧
    |((Count.det zStar.val z / (D : ℤ) : ℤ) : ℝ)| ≤ Ct * Y

/-- One basis and one box are chosen before all the positions. The common
orientation sign epsilon is also chosen before all positions and coordinates.
The lower bounds 1 <= A,B make lattice-point counting convenient for B2. -/
def BoxExists (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (Y Ct : ℝ) : Prop :=
  ∃ (B : Mat) (A A' : ℝ) (epsilon : ℤ),
    (epsilon = 1 ∨ epsilon = -1) ∧ B.det = epsilon * (D : ℤ) ∧
    1 ≤ A ∧ 1 ≤ A' ∧
    A * A' ≤ boxConstant Ct * Y ∧
    A ≤ boxConstant Ct * Y ^ (0.8 : ℝ) ∧
    A' ≤ boxConstant Ct * Y ^ (0.8 : ℝ) ∧
    (∀ z : Count.Vec, InStrip X zStar D Y Ct z →
      ∃ k : Count.Vec, z = act B k ∧ |(k.1 : ℝ)| ≤ A ∧ |(k.2 : ℝ)| ≤ A') ∧
    (∀ k l : Count.Vec,
      Count.det (act B k) (act B l) = epsilon * (D : ℤ) * Count.det k l ∧
      Count.det (act B k) (act B l) / (D : ℤ) = epsilon * Count.det k l)

/-- The concrete non-vacuity position set. -/
def fixturePoints : Finset Count.Vec := {Count.e1, (1, 2)}

/-- Negative determinant pins the common orientation sign. -/
def fixtureMatrix : Mat := !![-1, 0; 10, 2]

/-- Only Y and d0 matter for the first test. -/
def fixtureKern : Dirty.Kern where
  Y := 1024
  d0 := 2
  η := fun _ => 1
  ψ1 := fun _ => 1
  cmp := fun _ => 0

/-- Closed arithmetic controls: coordinate order, Euclidean norm, determinant
orientation, integer quotient and the zero-distance control for FirstTest. -/
def DefsPins : Prop :=
  latticePoint 1024 ((1 : ℝ) / 5) (5, -1) = ((5 : ℝ) / 1024, 0) ∧
  latticeLength 1 0 (3, 4) = 5 ∧
  latticeLength 1024 ((1 : ℝ) / 5) (5, -1) = (5 : ℝ) / 1024 ∧
  boxConstant 0 = 1024 ∧ boxConstant 1 = 1156 ∧
  fixtureMatrix.det = -2 ∧
  act fixtureMatrix (-1, 5) = Count.e1 ∧
  act fixtureMatrix (-1, 6) = (1, 2) ∧
  Count.det (-1, 5) (-1, 6) = -1 ∧
  Count.det (act fixtureMatrix (-1, 5)) (act fixtureMatrix (-1, 6)) / (2 : ℤ) = 1 ∧
  Dirty.dZ ((1 : ℝ) / 5) = (1 : ℝ) / 5 ∧
  Dirty.dZ ((3 : ℝ) / 5) = (2 : ℝ) / 5 ∧
  Dirty.dZ (5 * ((1 : ℝ) / 5)) = 0 ∧ fixturePoints.card = 2 ∧
  (∀ (X : Dirty.Data) (zStar : X.Zz.Pos),
    zStar.val = Count.e1 → X.Zz.points = fixturePoints →
      InStrip X zStar 2 1024 1 Count.e1 ∧
      InStrip X zStar 2 1024 1 (1, 2) ∧
      ¬ InStrip X zStar 3 1024 1 (1, 2) ∧
      ¬ InStrip X zStar 2 1024 0 (1, 2) ∧
      ¬ InStrip X zStar 2 1024 1 (1, 4))

end Box
