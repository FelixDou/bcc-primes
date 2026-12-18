import BoxB1NonVac

namespace Box

noncomputable section

def nvPositions : Count.PositionSet (-(1 : ℝ) / 10) where
  points := fixturePoints
  primitive := by
    intro z hz
    simp only [fixturePoints, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num [Count.Primitive, Count.e1]
  root_mem := by simp [fixturePoints]
  ratio_bounds := by
    intro z hz z' hz'
    simp only [fixturePoints, Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;>
      norm_num [Count.tau, Count.e1]

def nvCompanions : Count.CompanionChoice nvPositions where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    have hz := z.property
    simp only [nvPositions, fixturePoints, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> simp [Count.det, hz, Count.e1]

noncomputable abbrev nvX : Dirty.Data where
  K := 1
  J := 1
  band := fun _ => {2, 3}
  w := fun _ => 0
  ρ := -(1 : ℝ) / 10
  Zz := nvPositions
  W := nvCompanions

def nvZStar : nvX.Zz.Pos := ⟨Count.e1, by simp [nvX, nvPositions, fixturePoints]⟩

def nvQ2 : Dirty.Site nvX := ⟨0, 2, by norm_num [Dirty.P, nvX]⟩
def nvQ3 : Dirty.Site nvX := ⟨0, 3, by norm_num [Dirty.P, nvX]⟩

theorem nvQ_ne : nvQ2 ≠ nvQ3 := by
  intro h
  have hval : (2 : ℕ) = 3 := congrArg (Dirty.val (X := nvX)) h
  norm_num at hval

theorem nv_sites : (Finset.univ : Finset (Dirty.Site nvX)) = {nvQ2, nvQ3} := by
  ext q
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨i, p, hp⟩ := q
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have h : p = 2 ∨ p = 3 := by
    simpa [Dirty.P, nvX] using (Finset.mem_filter.mp hp).1
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem nv_isG : Reg.IsG (Dirty.setup nvX) Finset.univ := by
  change ∀ i : Fin 1, ((Finset.univ : Finset (Dirty.Site nvX)).filter
    (fun q => q.1 = i)).card = 2
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change ((Finset.univ : Finset (Dirty.Site nvX)).filter
    (fun q => q.1 = 0)).card = 2
  have hf : ∀ q : Dirty.Site nvX, q.1 = (0 : Fin 1) := fun _ => Subsingleton.elim _ _
  simp only [hf, Finset.filter_true]
  rw [nv_sites]
  simp [nvQ_ne]

noncomputable def nvState : Reg.State (Dirty.setup nvX) :=
  ⟨(nvZStar, Finset.univ), nv_isG⟩

theorem nv_rz : Count.r_z nvX.W nvZStar = (1 : ℝ) / 10 := by
  norm_num [Count.r_z, Count.r, Count.w_z, Count.tau, nvX, nvZStar,
    nvCompanions, Count.e1]

theorem nv_power02 : (1024 : ℝ) ^ (0.2 : ℝ) = 4 := by
  calc
    (1024 : ℝ) ^ (0.2 : ℝ) = ((2 : ℝ) ^ (10 : ℝ)) ^ (0.2 : ℝ) := by norm_num
    _ = (2 : ℝ) ^ ((10 : ℝ) * (0.2 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = 4 := by norm_num

theorem nv_powerNeg07 : (1024 : ℝ) ^ (-0.7 : ℝ) = (1 : ℝ) / 128 := by
  calc
    (1024 : ℝ) ^ (-0.7 : ℝ) = ((2 : ℝ) ^ (10 : ℝ)) ^ (-0.7 : ℝ) := by norm_num
    _ = (2 : ℝ) ^ ((10 : ℝ) * (-0.7 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = (1 : ℝ) / 128 := by norm_num [Real.rpow_neg]

end

end Box
