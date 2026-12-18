import C1Proof332
import NV333
import C2Proof
import C2Pins
import NV342C
import BoundOps336
import Compress330
import P2Proof
import EnlMain
import CmpBound336
import P5Main
import CmpIdent336
import RV334Root
import E0Proof

/-!
Outside audit of Clean, part 1: the module's closed chain composed outside the gate. Every term
below is a proof the gate accepted, applied to the proofs of the nodes it was checked with (`--uses`, in the
recorded order). Nothing is assumed.
-/

namespace AuditClean

theorem c1 : CleanC1.C1 := C1P332.c1
theorem c1NonVac : CleanC1.C1NonVac := NV333.c1NonVac
theorem c2 : CleanC2.C2 := C2P.main
theorem c2NonVac : CleanC2.C2NonVac := C2P.nonvac

theorem cmpIdent : Clean.CmpIdent := Short336.cmpIdent
theorem e0Bound : Clean.E0Bound := E0Bound_of_C1_C2_CmpIdent c1 c2 cmpIdent
theorem boundOps : Clean.BoundOps := Short336.boundOps
theorem compress : Clean.Compress := Compress330.compress
theorem sharedDecomp : Clean.SharedDecomp := P2.sharedDecomp
theorem enlErr : Clean.EnlErr := Clean.Enl.enlErr
theorem cmpBound : Clean.CmpBound := Short336.cmpBound
theorem blockRed : Clean.BlockRed := P5.blockRed

theorem c3 : Clean.C3 :=
  RV334.c3_of_pieces boundOps compress sharedDecomp enlErr cmpBound blockRed e0Bound
theorem c3NonVac : Clean.C3NonVac := NV342.main

theorem all : CleanC1.C1 ∧ CleanC1.C1NonVac ∧ CleanC2.C2 ∧ CleanC2.C2NonVac ∧ Clean.C3 ∧ Clean.C3NonVac :=
  ⟨c1, c1NonVac, c2, c2NonVac, c3, c3NonVac⟩

end AuditClean
