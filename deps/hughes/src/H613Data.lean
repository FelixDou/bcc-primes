import HeadNonvac605

namespace HeadV613

/-- One admissible position and its determinant-one companion. -/
def onePosition : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]

def oneCompanion : Count.CompanionChoice onePosition where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det, Count.e1]

noncomputable def exactBand (c w : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊Real.exp (c*w)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))

noncomputable def bandData (K J : ℕ) (c : ℝ) (w : Fin K → ℝ) : Dirty.Data where
  K := K
  J := J
  band := fun i => exactBand c (w i)
  w := w
  ρ := 0
  Zz := onePosition
  W := oneCompanion

theorem in_exactBand (c w : ℝ) (p : ℕ) (hp : p.Prime)
    (hlo : Real.exp w < (p : ℝ)) (hhi : (p : ℝ) ≤ Real.exp (c*w)) :
    p ∈ exactBand c w := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_, hp, hlo⟩
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hhi)

end HeadV613
