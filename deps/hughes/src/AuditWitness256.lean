import DirtyT2

namespace Audit256
open Reg Dirty

def s : State Reg.tiny := ⟨((0 : Fin 2), ({(0 : Fin 2)} : Finset (Fin 2))), by decide⟩
def t : State Reg.tiny := ⟨((0 : Fin 2), ({(1 : Fin 2)} : Finset (Fin 2))), by decide⟩
def q : Quad Reg.tiny := ⟨(s, fun _ => none), by intro p hp; rfl⟩
def q' : Quad Reg.tiny :=
  ⟨(t, fun (p : Fin 2) => if p = (0 : Fin 2) then some (0 : Fin 3) else none), by decide⟩
def qb : QuadB Reg.tiny 1 := ⟨q, by decide⟩
def qb' : QuadB Reg.tiny 1 := ⟨q', by decide⟩

theorem root_positive (D : Setup) (p : D.S) : 0 < Real.sqrt (Reg.n D p : ℝ) := by
  apply Real.sqrt_pos.2
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (D.L p))

theorem overlap_nonzero (D : Setup) (p : D.S) : Reg.ov D p ≠ 0 := by
  unfold Reg.ov
  exact_mod_cast (inv_ne_zero (ne_of_gt (root_positive D p)))

theorem weight_positive (D : Setup) (r : Quad D) : 0 < gw D r := by
  unfold gw
  exact Finset.prod_pos (fun p _ => inv_pos.mpr (root_positive D p))

theorem aaa_entry : AAAof Reg.tiny (fun _ => True) (fun _ _ => 1) s t = 1 := by
  have hj : Reg.Joined Reg.tiny s t := by unfold Reg.Joined; decide +kernel
  have hc : (∏ i : Fin Reg.tiny.K, (Reg.tiny.V i * ((Reg.tiny.J : ℝ) + 1))⁻¹) = 1 := by
    have hv : ∀ i : Fin Reg.tiny.K, Reg.tiny.V i = 1 := by intro i; rfl
    have hj0 : (Reg.tiny.J : ℝ) = 0 := Nat.cast_zero
    simp only [hv, hj0, zero_add, mul_one, inv_one, Finset.prod_const_one]
  simp only [AAAof, hj, and_self, ite_true, hc, Complex.ofReal_one, mul_one]

theorem nonzero_entry :
    Reg.MB Reg.tiny (AAAof Reg.tiny (fun _ => True) (fun _ _ => 1)) ∅ Finset.univ 1 qb qb' ≠ 0 := by
  have hout : ∀ p ∈ (Reg.grp s ∪ Reg.grp t)ᶜ, q.1.2 p = q'.1.2 p := by decide
  have harr : ∀ p ∈ Reg.grp s \ Reg.grp t,
      q'.1.2 p = some (Reg.tiny.line (Reg.pos s) p) := by decide
  have hdep : ∀ p ∈ Reg.grp t \ Reg.grp s, q.1.2 p = none := by decide
  change (((AAAof Reg.tiny (fun _ => True) (fun _ _ => 1) s t *
    (∏ p ∈ (Reg.grp s ∪ Reg.grp t)ᶜ, if q.1.2 p = q'.1.2 p then 1 else 0)) *
    (∏ p ∈ Reg.grp s \ Reg.grp t,
      if Reg.tiny.band p ∈ (Finset.univ : Finset (Fin Reg.tiny.K)) then
        (if q'.1.2 p = some (Reg.tiny.line (Reg.pos s) p) then 1 else 0)
      else (if q'.1.2 p = none then Reg.ov Reg.tiny p else 0))) *
    (∏ p ∈ Reg.grp t \ Reg.grp s,
      if Reg.tiny.band p ∈ (∅ : Finset (Fin Reg.tiny.K)) then
        (if q.1.2 p = some (Reg.tiny.line (Reg.pos t) p) then 1 else 0)
      else (if q.1.2 p = none then Reg.ov Reg.tiny p else 0))) ≠ 0
  rw [aaa_entry]
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero one_ne_zero
      exact Finset.prod_ne_zero_iff.mpr (fun p hp => by simp only [hout p hp, ite_true]; exact one_ne_zero)
    · exact Finset.prod_ne_zero_iff.mpr (fun p hp => by
        simp only [Finset.mem_univ, ite_true, harr p hp]
        exact one_ne_zero)
  · exact Finset.prod_ne_zero_iff.mpr (fun p hp => by
      simp only [Finset.notMem_empty, ite_false, hdep p hp, ite_true]
      exact overlap_nonzero Reg.tiny p)

theorem nonzero_weighted :
    ‖Reg.MB Reg.tiny (AAAof Reg.tiny (fun _ => True) (fun _ _ => 1)) ∅ Finset.univ 1 qb qb'‖ *
      (gw Reg.tiny qb.1 / gw Reg.tiny qb'.1) ≠ 0 := by
  exact mul_ne_zero (norm_ne_zero_iff.mpr nonzero_entry)
    (ne_of_gt (div_pos (weight_positive Reg.tiny qb.1) (weight_positive Reg.tiny qb'.1)))

theorem nonvacuity : T2NonVac := by
  refine ⟨?_, qb, qb', nonzero_entry, nonzero_weighted⟩
  intro i
  change (0 : ℝ) ≤ 1
  norm_num

end Audit256
