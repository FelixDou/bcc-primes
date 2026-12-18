import AdmGate863
import AssemblyProof866
import Cauchy852
import EngAsmRoot869
import EngLivePlan853
import PinsProof848
import Prove860
import QBound857
import UnityGate863

/-!
Outside audit of Engine. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditEA

theorem n39 : EngineAsm.Plan.PartUnity := EngineAsm.Gate863.partUnity
theorem n45 : EngineAsm.Plan.AdmBasic := EngineAsm.Gate863.admBasic
theorem n48 : EngineAsm.Plan.ScaleFit := EngineAsm.Audit860.scaleFit
theorem n49 : EngineAsm.Plan.DyadicSplit := EngineAsm.Audit860.dyadicSplit
theorem n50 : EngineAsm.Plan.CauchyStep := Cauchy852.cauchyStep
theorem n58 : EngineAsm.Plan.QBound := QBound857.qBound
theorem n59 : EngineAsm.Plan.Assembly := EngineAsm.AssemblyProof866.assembly
theorem n36 : EngineAsm.EngAsm := EngAsmRoot869.engAsm n39 n45 n48 n49 n50 n58 n59
theorem n40 : EngineAsmPins.Pins := PinsProof848.pins
theorem n60 : EngineAsm.Plan.EngLive := EngLivePlan853.engLive_plan

end AuditEA
