import Comp885
import ConductorAssembly907
import EI900
import Holder890
import InducedDraft888
import LargeSieve890
import Ls905Reduction
import LsAbsFable
import LsDyadic890
import OrthogonalityDraft888
import PinsProof893
import ProgressionEstimate893
import Separation897
import Tail885
import TotientIdentity890
import TypeILiveProof
import Weighted908

/-!
Outside audit of TypeI. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditTI

theorem n26 : TypeIPlan.ProgressionEstimate := ProgressionProof893.estimate893
theorem n11 : TypeI.ApBody := Audit885.apBody_of_progression n26
theorem n16 : TypeIPlan.Induced := TypeIPricing888.induced_local
theorem n17 : TypeIPlan.Separation := Sep897.separation
theorem n15 : TypeIPlan.LargeSieve := Price890.largeSieve
theorem n20 : TypeIPlan.LsDyadic := Price890.lsDyadic_of n15
theorem n23 : TypeIPlan.TotientLog := Price890.totientLog
theorem n19 : TypeIPins.Pins := PinsProof893.pins893
theorem n24 : TypeIPlan.LsReduction := Ls905.reduction n16 n17 n20 n23 n19
theorem n25 : TypeIPlan.LsAbsorption := LsAbsFable.lsAbsorption
theorem n12 : TypeI.LsBody := Audit885.lsBody_of_reduction_absorption n24 n25
theorem n18 : TypeIPlan.Orthogonality := TypeIPricing888.orthogonality_local
theorem n27 : TypeIPlan.ErrorIdentity := ErrorId900.errorIdentity_from_inputs n18 n16
theorem n22 : TypeIPlan.HolderStep := Price890.holderStep
theorem n28 : TypeIPlan.ConductorMoments := Conductor907.main n26
theorem n30 : TypeIPlan.TailFirstMoment := Audit885T.tailFirstMoment_of_lsBody n12
theorem n31 : TypeIPlan.WeightedTail := Price908.weightedTail_of n12 n22 n28 n30
theorem n13 : TypeI.TypeIBody := Audit885.typeIBody_of_errorIdentity_weightedTail n27 n31
theorem n21 : TypeILive.Live := TypeILiveProof.live

end AuditTI
