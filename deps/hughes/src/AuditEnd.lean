import O566
import CmpRealGate
import EndPinsProof575
import W578Main
import N579Main
import ComposeKK577
import ComposeBij577
import Weights588
import Window588
import JoinedOmission593
import FK591
import ComposeCollapse577
import MassSum593
import ComposeList577
import FiberStates596
import Prim596
import PsiOnRaw596
import ComposeScale577

/-!
Outside audit of Endpoint. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
n52, n46, n92 are second registrations of the statements of n29, n72, n89 with the same proof declaration.
-/
namespace AuditEnd

theorem n30 : EngineEnd.CmpNuReal := CmpRealGate.cmpNuReal
theorem n29 : EngineEndPins567.Pins := EngineEndPins575.pins
theorem n34 : EngineEnd.W := W578.W_holds
theorem n38 : EngineEnd.NonvacO565 := EndV579.main
theorem n72 : EngineEndPlan.KKConj := ComposeKK577.kk n30
theorem n75 : EngineEndPlan.Weights := EngineEndWeights588.weights
theorem n76 : EngineEndPlan.Window := EngineEndWindow588.window
theorem n82 : EngineEndPlan.JoinedOmission := Joined593.joinedOmission
theorem n86 : EngineEndPlan.FiberStates := Fable596FS.fiberStates
theorem n85 : EngineEndPlan.Prim := Fable596Prim.prim
theorem n84 : EngineEndPlan.PsiOnRaw := Fable596Psi.psiOnRaw
theorem n89 : EngineEndPlan.FiberKernel := EngineEndFK591.fiberKernel n86
theorem n90 : EngineEndPlan.JoinedTupleMass := Mass593.joinedTupleMass
theorem n77 : EngineEndPlan.Collapse := ComposeCollapse577.collapse n76 n82
theorem n80 : EngineEndPlan.ListPair := ComposeList577.lists n75 n90
theorem n88 : EngineEndPlan.ScaleId := ComposeScale577.scale n72 n89
theorem n28 : EngineEnd.Bij := ComposeBij577.bij n88 n77 n80
theorem n37 : EngineEnd.O := EngineEndO566.o_of_bij n28

end AuditEnd
