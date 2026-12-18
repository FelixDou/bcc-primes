import BoxDefs

namespace BoxPieces

/-- Columns are D times the chosen companion and the distinguished position. -/
def baseMatrix (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) : Box.Mat :=
  !![(D : ℤ) * (Count.w_z X.W zStar).1, zStar.val.1;
     (D : ℤ) * (Count.w_z X.W zStar).2, zStar.val.2]

/-- Exact determinant and integer quotient, including either orientation. -/
def DetIdentity : Prop :=
  ∀ (B : Box.Mat) (D : ℕ) (eps : ℤ), 1 ≤ D → B.det = eps * (D : ℤ) →
    ∀ k l : Count.Vec,
      Count.det (Box.act B k) (Box.act B l) = eps * (D : ℤ) * Count.det k l ∧
      Count.det (Box.act B k) (Box.act B l) / (D : ℤ) = eps * Count.det k l

/-- All points of the original strip enter the scalar lattice rectangle. -/
def StripTransport : Prop :=
  (∀ (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ),
    (baseMatrix X zStar D).det = -(D : ℤ)) ∧
  (∀ (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (Y Ct : ℝ),
    1 ≤ Y → ∀ z : Count.Vec, Box.InStrip X zStar D Y Ct z →
      ∃ u : Count.Vec, z = Box.act (baseMatrix X zStar D) u ∧
        |(Box.latticePoint Y (Box.alpha X zStar D) u).1| ≤ Ct ∧
        (1 : ℝ) / 16 ≤ (Box.latticePoint Y (Box.alpha X zStar D) u).2 ∧
        (Box.latticePoint Y (Box.alpha X zStar D) u).2 ≤ 16)

end BoxPieces
