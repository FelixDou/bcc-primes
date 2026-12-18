import CleanDefs
import CompactWitness

/-! Verification review (n32): kernel check that the witness discharges the frozen
`Clean.PsiRep` (CleanDefs.lean 6ab9c62f..., n18) and the psi-clauses of `Clean.C3NonVac` (n31) in their
exact frozen shapes, with psim = T0 = G0 = G1 = 1; plus the planned C3NonVac entry value. -/

open MeasureTheory Set
set_option pp.numericTypes true

namespace Rev324

/-- (1) The witness's local `PsiRep` is accepted as the frozen `Clean.PsiRep` (definitional unfolding only). -/
theorem psiRep_frozen : Clean.PsiRep CompactWitness.psi CompactWitness.g 1 1 :=
  CompactWitness.witness.1

/-- (1') The same via `Iff.rfl`: the two definitions agree for every argument. -/
theorem psiRep_same (p : ℝ → ℝ) (f : ℝ → ℂ) (a c : ℝ) :
    Clean.PsiRep p f a c ↔ CompactWitness.PsiRep p f a c := Iff.rfl

/-- A kernel record carrying the witness as `ψ1` (the other fields are the planned C3NonVac data). -/
noncomputable def kW : Dirty.Kern where
  Y := 8
  d0 := 1
  η := fun x => if 1 ≤ x ∧ x ≤ 4 then 1 else 0
  ψ1 := CompactWitness.psi
  cmp := Dirty.cmpM1 1 1 8

/-- (2) The psi-conjuncts of `Clean.C3NonVac`, copied in their frozen order and shape, with
`ψm = 1`, `T0 = 1`, `G0 = G1 = 1`, `g = CompactWitness.g`, for every `Kern` whose `ψ1` is the witness. -/
theorem psi_conjuncts (k : Dirty.Kern) (hk : k.ψ1 = CompactWitness.psi) :
    ∃ (ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ),
      (∀ x, |k.ψ1 x| ≤ ψm) ∧ (∀ x, T0 < |x| → k.ψ1 x = 0) ∧ Clean.PsiRep k.ψ1 g G0 G1 ∧
      ψm = 1 ∧ T0 = 1 ∧ G0 = 1 ∧ G1 = 1 := by
  rw [hk]
  exact ⟨1, 1, 1, 1, CompactWitness.g, CompactWitness.witness.2.2.2.1,
    fun x hx => CompactWitness.witness.2.2.1 x hx.le, CompactWitness.witness.1, rfl, rfl, rfl, rfl⟩

/-- (3) The planned C3NonVac entry (note on n31): `z = e1`, `z' = (1,-2)`, `D = 1`, `a = 13`, `b = 11`,
`Y = 8`, `d0 = 1`, `η = 1_[1,4]`. The common factor `env` of (eq:kernel) equals `ψ1(-1/4) > 0`. -/
theorem planned_env_pos : 0 < Dirty.env kW Count.e1 (1, -2) 1 13 11 := by
  have hdet : Count.det Count.e1 (1, -2) = -2 := by decide
  have hq : ((Count.det Count.e1 (1, -2) / ((1 : ℕ) : ℤ) : ℤ) : ℝ) / kW.Y = -(1/4 : ℝ) := by
    rw [hdet]; simp [kW]; norm_num
  have hpsi : 0 < CompactWitness.psi (-(1/4 : ℝ)) := by
    rw [CompactWitness.psi_pos_iff]; norm_num [abs_of_neg]
  unfold Dirty.env
  rw [if_pos (by rw [hdet]; norm_num), hq]
  simp only [kW]
  norm_num
  exact hpsi

/-- (4) Non-vacuity: `g` is not the zero function (forced by the representation at `s = 0`). -/
theorem g_ne_zero : CompactWitness.g ≠ fun _ => 0 := by
  intro h
  have h0 := CompactWitness.witness.1.2.1 0
  rw [h] at h0
  simp at h0
  exact (ne_of_gt CompactWitness.psi_zero_pos) h0

/-- (5) Controls in the frozen interface: undersized constants are refuted, not merely unproved. -/
theorem control_G0 : ¬ Clean.PsiRep CompactWitness.psi CompactWitness.g 0 1 :=
  CompactWitness.zero_mass_control

theorem control_T0 : ¬ (∀ x : ℝ, (1/8 : ℝ) < |x| → CompactWitness.psi x = 0) := by
  intro h
  have := h (-(1/4)) (by norm_num [abs_of_neg])
  have hp : 0 < CompactWitness.psi (-(1/4 : ℝ)) := by
    rw [CompactWitness.psi_pos_iff]; norm_num [abs_of_neg]
  linarith

end Rev324
