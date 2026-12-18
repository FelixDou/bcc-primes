import AdmProof766
import BandSplit770
import CoefProof771
import FromParts770
import MalPointProof773
import MvMajProof772
import MvMajRoot772
import NonVacProof765
import PinsProof759
import Root770
import SmallProof774
import SparseProof775
import TauProof766

/-!
Outside audit of ArcL2. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditAL

theorem n15 : ArcsALPlan.CoefBound := CoefProof771.coefBound771
theorem n16 : ArcsALPlan.Tau2 := ArcsALTau766.tau2_766
theorem n17 : ArcsALPlan.MvMajFromCoef := MvMajProof772.main
theorem n9 : ArcsAL.MvMaj := MvMajRoot772.root n15 n16 n17
theorem n18 : ArcsALPlan.AdmBounds := ArcsALAdm766.admBounds766
theorem n19 : ArcsALPlan.MalPoint := MalWork773.malPoint
theorem n20 : ArcsALPlan.SmallPart := ArcsALSmall774.smallPart774
theorem n22 : ArcsALPlan.SparsePart := SparseWork775.sparsePart
theorem n23 : ArcsALPlan.BandSplit := Audit770Band.bandSplit
theorem n24 : ArcsALPlan.ArcL2FromParts := Audit770FromParts.fromParts
theorem n10 : ArcsAL.ArcL2 := Audit770Root.arcL2_of_parts n9 n18 n19 n20 n22 n23 n24
theorem n12 : ArcsAL.NonVacAL := NonVacProof765.nonVacAL
theorem n14 : ArcsALPins.Pins := PinsProof759.pins

end AuditAL
