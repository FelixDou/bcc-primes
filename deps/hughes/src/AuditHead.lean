import Tau2Proof
import Split608Proof
import Tau612Bridge
import H613Main
import H617Root
import Tau1P630
import HeadHnu632
import PrimCore635
import Scales631Main
import AvgP637
import HeadPairs632
import Prim635
import Pair641Main
import T0B643
import HeadGcdMain642
import WIns636Main
import DiscT0B650
import Pins648Main
import StrongPC650

/-!
Outside audit of Headline. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditHead

theorem n41 : Tau2Stmt.Tau2 := Tau2Proof.main
theorem n24 : EngineHead.Split := Split608.split
theorem n30 : EngineHeadPlan.Tau2 := Tau612Bridge.from_real n41
theorem n35 : EngineHead.NonvacH := HeadV613.main
theorem n51 : EngineHeadPlan.Tau1 := Tau1P630.main
theorem n54 : EngineHeadPlan.HnuBound := HeadHnu632.main
theorem n61 : EngineHeadPlan.PrimCore := PrimCore635.main
theorem n65 : EngineHeadPlan.Scales := Scales631.main
theorem n52 : EngineHeadPlan.Avg := AvgP637.main
theorem n70 : EngineHeadPlan.PairCount := HeadPairs632.main
theorem n60 : EngineHeadPlan.Prim := Prim635.main n61
theorem n66 : EngineHeadPlan.PairBound := PairBound641.pairBound_of n51 n41 n54
theorem n68 : EngineHeadPlan.T0Bound := T0B643.main n60 n41 n54 n70
theorem n67 : EngineHeadPlan.GcdBound := HeadGcd642.main n66 n70
theorem n69 : EngineHeadPlan.WIns := WIns636.main n66 n70
theorem n83 : Audit626Shapes.DiscT0Bound := DiscT0B650.main n60 n41 n54 n70
theorem n63 : EngineHeadPins602.Pins := Pins648.main
theorem n79 : Audit626Shapes.StrongPairCount := StrongPC650.main n70
theorem n26 : EngineHead.H := H617.h_of n24 n52 n65 n67 n68 n69

end AuditHead
