import M1Proof
import NonVacProof
import RootProof362
import NonVacProof362
import EpsProof362
import BoundProof362
import PowerProof362
import M3RootProof
import M3aProof
import M3bProof
import M3NonVacProof
import M3PinsProof
import M4Proof
import M4NonVacProof

/-!
Outside audit of Main, part 1: the module's closed chain composed outside the gate. Every term
below is a proof the gate accepted, applied to the proofs of the nodes it was checked with (`--uses`, in the
recorded order: n14 ← n19 n20 n21; n16 ← n15 n9 n11 n13). Nothing is assumed.
-/

namespace AuditMain

theorem m1 : MainM1.M1 := MainM1.m1
theorem m1NonVac : MainM1.M1NonVac := MainM1.m1NonVac
theorem m2 : MainM2.M2 := M2Proof362.root M2Proof362.eps M2Proof362.bound M2Proof362.power
theorem m2NonVac : MainM2.M2NonVac := M2Proof362.nonvac
theorem m3 : MainM3.M3 :=
  M3Proof.root M3IndependentAudit.checked_pins M3Proof.part_a M3Proof.part_b M3Proof.nonvac
theorem m4 : MainM4.M4 := M4Proof.main
theorem m4NonVac : MainM4.M4NonVac := M4NonVacProof.main

theorem all : MainM1.M1 ∧ MainM1.M1NonVac ∧ MainM2.M2 ∧ MainM2.M2NonVac ∧ MainM3.M3 ∧
    MainM4.M4 ∧ MainM4.M4NonVac :=
  ⟨m1, m1NonVac, m2, m2NonVac, m3, m4, m4NonVac⟩

end AuditMain
