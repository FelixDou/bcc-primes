import T1Proof
import DirtySchur262
import T2SumFPf
import T2SumBkPf
import T2DetSPf
import T2DetTPf
import DirtyT2Root262
import Raw268
import R271Root
import RawBk1Proof272
import T3Root275
import CompCol274
import CompMirror274
import DirtyNorm279
import T4Root283
import AuditWitness256
import Nv286Main
import T4nvMain

/-!
Outside audit of Dirty, part 1: the module's closed chain composed outside the gate. Every term
below is a proof the gate accepted, applied to the proofs of the nodes it was checked with (`--uses`, in
the recorded order). Nothing is assumed.
-/

namespace AuditDirty

theorem t1 : Count.T1 := Count.T1Pf.t1_holds

theorem schur : Dirty.Schur := Dirty.schur_proof262
theorem summandsF : Dirty.SummandsF := Dirty.P263.summandsF_holds
theorem summandsBk : Dirty.SummandsBk := Dirty.P263.summandsBk_holds
theorem detS : Dirty.DetS := Dirty.P263.detS_holds
theorem detT : Dirty.DetT := Dirty.P263.detT_holds
theorem t2 : Dirty.T2 := Dirty.t2_of schur summandsF summandsBk detS detT

theorem rawF0 : Dirty.RawF0 := Dirty.P268.rawF0 t1 summandsF detS
theorem rawF1 : Dirty.RawF1 := Dirty.R271.rawF1 t1 summandsF detS
theorem rawBk0 : Dirty.RawBk0 := Dirty.P268.rawBk0 t1 summandsF detS
theorem rawBk1 : Dirty.RawBk1 := Dirty.RawMirror272.rawBk1_of_rawF1 rawF1
theorem t3 : Dirty.T3 := Dirty.Root275.root rawF0 rawF1 rawBk0 rawBk1

theorem compF0 : Dirty.CompF0 := Dirty.CompCol274.compF0 t1 summandsF detS
theorem compBk0 : Dirty.CompBk0 := Dirty.CompMirror274.compBk0 compF0
theorem dirtyNorm : Dirty.DirtyNorm :=
  Dirty.Norm279.dirtyNorm schur rawF0 rawBk0 rawF1 rawBk1 compF0 compBk0
theorem t4 : Dirty.T4 := Dirty.t4_from_pieces283 compF0 compBk0 dirtyNorm

theorem nonvac2 : Dirty.T2NonVac := Audit256.nonvacuity
theorem nonvac3 : Dirty.T3NonVacSep := Dirty.Nv286.t3NonVacSep
theorem nonvac4 : Dirty.T4NonVac := Dirty.T4nv.t4NonVac

theorem all : Count.T1 ∧ Dirty.T2 ∧ Dirty.T3 ∧ Dirty.T4 ∧
    Dirty.T2NonVac ∧ Dirty.T3NonVacSep ∧ Dirty.T4NonVac :=
  ⟨t1, t2, t3, t4, nonvac2, nonvac3, nonvac4⟩

end AuditDirty
