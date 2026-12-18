import RootZCompanions

namespace RootZInvariant
open Reg Count Dirty Engine EngineRoot RootZCompanions

/-- Proof fields do not add choices to a position set with fixed points. -/
theorem position_eq {ρ : ℝ} (P Q : PositionSet ρ) (h : P.points = Q.points) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- A change of companions preserves the entire goodness predicate. -/
theorem good_eq (K J : ℕ) (band : Fin K → Finset ℕ) (w : Fin K → ℝ)
    (ρ : ℝ) (P : PositionSet ρ) (W W' : CompanionChoice P) (k : Kern) :
    Good (⟨K,J,band,w,ρ,P,W⟩ : Data) k = Good (⟨K,J,band,w,ρ,P,W'⟩ : Data) k := by
  funext st
  apply propext
  let X : Data := ⟨K,J,band,w,ρ,P,W⟩
  let X' : Data := ⟨K,J,band,w,ρ,P,W'⟩
  change (Test1r X k (grp st) (r_z W (pos st)) ∧ Test2r X (grp st) (r_z W (pos st))) ↔
    (Test1r X k (grp st) (r_z W' (pos st)) ∧ Test2r X (grp st) (r_z W' (pos st)))
  rw [lift_difference P W W' (pos st)]
  exact (tests_int_period X k (grp st) (r_z W (pos st)) _).symm

/-- With the same positions and bands, only the goodness predicate could depend on W. -/
theorem sumG_eq (K J : ℕ) (band : Fin K → Finset ℕ) (w : Fin K → ℝ)
    (ρ : ℝ) (P : PositionSet ρ) (W W' : CompanionChoice P) (k : Kern) (R : ℕ) :
    sumG (⟨K,J,band,w,ρ,P,W⟩ : Data) k R = sumG (⟨K,J,band,w,ρ,P,W'⟩ : Data) k R := by
  unfold sumG
  rw [good_eq K J band w ρ P W W' k]
  rfl

/-- There are no range assumptions in this companion-invariance assertion. -/
theorem root_invariance (X : Data) (ν : ℤ) (A B T s t0 r : ℝ)
    (Xr Xr' : Data) (k : Kern) (R : ℕ)
    (h : IsRootData X ν A B T s t0 r Xr)
    (h' : IsRootData X ν A B T s t0 r Xr') : sumG Xr k R = sumG Xr' k R := by
  obtain ⟨P,W,hP,rfl⟩ := h
  obtain ⟨Q,W',hQ,rfl⟩ := h'
  have hPQ : P = Q := position_eq P Q (hP.trans hQ.symm)
  subst Q
  exact sumG_eq X.K X.J X.band X.w ((ν : ℝ) * r) P W W' k R

end RootZInvariant
