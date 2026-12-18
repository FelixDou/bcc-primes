import Cof2Live1063

/-! proof module review check / n154: the actual `Dirty.Data` record (DirtyDefs.lean,
CountDefs.lean) realizes arbitrary `K`, widths and bands. One-point position set at `ρ = 0`. -/

namespace Rev1107

/-- `{e1}` is a position set at `ρ = 0`. -/
def onePt : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    simp [Count.Primitive, Count.e1]
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz
    subst hz'
    norm_num [Count.tau, Count.e1]

/-- The companion `(0,1)` of `e1`. -/
def comp : Count.CompanionChoice onePt where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.mp hz
    subst hz'
    simp [Count.det, Count.e1]

/-- A record with prescribed `K`, widths and bands. -/
noncomputable def mk (K : ℕ) (s : Fin K → ℝ) (b : Fin K → Finset ℕ) : Dirty.Data where
  K := K
  J := 0
  band := b
  w := s
  ρ := 0
  Zz := onePt
  W := comp

/-- The interface `unit.RealizesBands` of the n154 draft, stated here independently. -/
theorem realizes : ∀ (K : ℕ), 1 ≤ K →
    ∀ (s : Fin K → ℝ) (b : Fin K → Finset ℕ),
      ∃ X : Dirty.Data, ∃ hK : X.K = K,
        (∀ i : Fin X.K, X.w i = s (Fin.cast hK i)) ∧
        (∀ i : Fin X.K, X.band i = b (Fin.cast hK i)) :=
  fun K _ s b => ⟨mk K s b, rfl, fun _ => rfl, fun _ => rfl⟩


end Rev1107
