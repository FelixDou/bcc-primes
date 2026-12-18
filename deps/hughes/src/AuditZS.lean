import AsmGate696
import BoundsTools703
import CB684
import Contour695
import Dual689
import ExactSmoothed697
import FordAbsProof
import FordOne701
import HorizBound703
import KernelDom698
import LargeU695
import LeftBound703
import MellinW698
import NonVacS2F704
import ParamsError699
import ParamsProof699
import ParamsScalars699
import Pins701
import Plan706
import RectInvProof
import Root695
import S2ArithGate693
import S2C684
import SepGate692
import Shift695
import SmallAnalytic688
import SmallProof688
import SmoothErr702
import Trunc700
import ZetaRight687

/-!
Outside audit of ZetaSum. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditZS

theorem n9 : ArcsZSR.RectInv := P677R.rectInv_holds
theorem n16 : ArcsZSF.FordAbs := P677F.fordAbs_holds
theorem n18 : ArcsZSF.FordUniform := P677F.fordUniform_holds
theorem n15 : ArcsZSPlan.Dual := DualProof689.dual
theorem n24 : ArcsZSPlan.Sep := SepGateF692.sep
theorem n25 : ArcsZSPlan.ClassBound := ZsCB684.classBound_of n15 n24
theorem n27 : ArcsZSPlan.S2Arith := S2ArithGateF693.s2arith
theorem n10 : ArcsZS.S2 := ZsS2C684.s2_of n25 n27
theorem n14 : ArcsZSPlan.ZetaRight := ArcsZetaRight687.main
theorem n13 : ArcsZSPlan.Small := ZsSmall688.small
theorem n33 : ArcsZSRoute.SmoothErr := SmoothErr702.main
theorem n35 : ArcsZSRoute.MellinW := MellinW698.main
theorem n36 : ArcsZSRoute.KernelDom := KernelDom698.main
theorem n37 : ArcsZSRoute.ExactSmoothed := Exact697.main n35 n36
theorem n39 : ArcsZSRoute.Truncation := Trunc700.main n36
theorem n40 : ArcsZSRoute.Shift := ZsShift695.shift
theorem n41 : ArcsZSRoute.LeftBound := LeftBound703.main n36
theorem n42 : ArcsZSRoute.HorizBound := HorizBound703.main n36
theorem n43 : ArcsZSRoute.ZetaContour := ZsContour695.zetaContour
theorem n44 : ArcsZSRoute.Params := Params699.params
theorem n46 : ArcsZSRoute.LargeU := ZsLargeU695.largeU_of n33 n37 n39 n40 n41 n42 n43 n44
theorem n47 : ArcsZSRoute.Assembly := AsmF696.assembly
theorem n8 : ArcsZS.Z := ZsRoot695.root n13 n14 n46 n47
theorem n17 : ArcsZSPlan.Pins := ArcsPins701.main
theorem n19 : ArcsZSPlan.FordOne := ArcsFordOne701.main
theorem n22 : ArcsZSPlan.NonVacS2 := NVS2F704.nonVacS2
theorem n29 : ArcsZSPlan.Plan := ArcsZSPlan706.plan n13 n14 n15 n17 n19 n22 n24 n25 n27

end AuditZS
