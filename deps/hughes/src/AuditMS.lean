import Assembly741
import BCcentre737
import CoreCompRv752
import CorePins748
import DiscInv737
import ExactMC748
import ExactMu748
import FarRight740
import Ford734Main
import HoloInvL747
import HorizBound746
import InvLRoot741
import KernelDomMS745
import KhaleProof723
import LRight730
import LeftBound746
import LogBranch737
import MellinAssembly721
import MellinFactor721
import MellinHarm721
import MellinPartSum721
import MellinPlan721
import MellinRankin721
import MellinRoot721
import MellinScale721
import MellinWMS745
import MsttAssembly750
import MuAnalytic749
import MuAssembly749
import MuCore755
import MuParams755
import NonVacS2All724
import Params741
import Params758
import PartSumHalf750
import PinsProof723
import PrimRed732
import RegMsDefs723
import RegMvDefs723
import RegMvTargets723
import RegZsDefs723
import RegZsTargets723
import RevSplit743
import RightLineMC747
import RightLineZ748
import Roots748
import ShiftG747
import SmallT754
import SmoothErrMS745
import Trunc746
import UpperL739
import ZeroFreeKF740

/-!
Outside audit of Mellin. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditMS

theorem n6 : True := Proof723.registerMsDefs
theorem n60 : ArcsMSInvL.InvLAssembly := Assembly741.assembly
theorem n62 : ArcsMSInvL.ParamsInvL := Params741.params
theorem n67 : ArcsMSInvL.LogBranch := ArcsMSInvLLog737.logBranch
theorem n69 : ArcsMSInvL.BCcentre := ArcsMSInvLBC737.bcCentre
theorem n64 : ArcsMSInvL.DiscInv := ArcsMSInvLDisc737.discInv_of n67 n69
theorem n71 : ArcsMSInvL.FarRight := FarRight740.main
theorem n25 : ArcsMSPlan.LRight := LRight730.main
theorem n73 : ArcsMSInvL.UpperL := UpperL739.main n25
theorem n75 : ArcsMSInvL.ZeroFreeKF := ZeroFreeKF740.main
theorem n26 : ArcsMSPlan.InvL := InvLRoot741.root n60 n62 n64 n71 n73 n75
theorem n24 : ArcsMSPlan.PrimRed := PrimProbe732.main
theorem n72 : ArcsMSChain.SmallT := SmallT754.smallT n24
theorem n52 : ArcsMSChain.SmoothErrMC := ArcsMSC1SE745.smoothErrMC
theorem n53 : ArcsMSChain.MellinW := ArcsMSC2MW745.mellinW
theorem n54 : ArcsMSChain.KernelDom := ArcsMSC3KD745.kernelDom
theorem n55 : ArcsMSChain.ExactMC := ExactMC748.main n53 n54
theorem n56 : ArcsMSChain.RightLineMC := MSRight747.rightLineMC n71
theorem n57 : ArcsMSChain.TruncG := ArcsMSTrunc746.main n54
theorem n58 : ArcsMSChain.ShiftG := MSShift747.shiftG
theorem n59 : ArcsMSChain.HoloInvL := MSInvHol747.holoInvL
theorem n61 : ArcsMSChain.LeftBoundG := ArcsMSLeft746.main n54
theorem n63 : ArcsMSChain.HorizBoundG := ArcsMSHoriz746.main n54
theorem n65 : ArcsMSChain.ParamsMS := ArcsMSParams758.main
theorem n68 : ArcsMSChain.CoreMC := CoreCompRv752.coreMC_of n52 n55 n56 n57 n58 n59 n61 n63 n65
theorem n70 : ArcsMSChain.PartSumHalf := PartSumHalf750.main
theorem n74 : ArcsMSChain.MsttAssembly := MsttAssembly750.main
theorem n7 : ArcsMS.Mstt := Roots748.mstt_root n26 n72 n68 n70 n74
theorem n27 : ArcsMSPlan.Scale := MellinWork721.scale
theorem n28 : ArcsMSPlan.PartSum := MellinWork721.partSum
theorem n29 : ArcsMSPlan.SmoothHarm := MellinWork721.smoothHarm
theorem n30 : ArcsMSPlan.Factor := MellinWork721.factor
theorem n31 : ArcsMSPlan.Rankin := MellinWork721.rankin
theorem n32 : ArcsMSPlan.Assembly := MellinWork721.assembly
theorem n9 : ArcsMS.Mellin := MellinWork721.mellin_of n27 n28 n29 n30 n31 n32
theorem n81 : ArcsMSChain.BoxZeta := MuAnalytic749.boxZeta
theorem n76 : ArcsMSChain.ExactMu := ExactMu748.main n55
theorem n78 : ArcsMSChain.RightLineZ := RightLineZ748.main n71
theorem n80 : ArcsMSChain.ShiftMu := MuAnalytic749.shiftMu n58
theorem n82 : ArcsMSChain.SplitMu := RevSplit743.splitMu
theorem n83 : ArcsMSChain.ParamsMu := MuParams755.main
theorem n79 : ArcsMSChain.MuCore := MuCore755.main n52 n76 n78 n57 n80 n61 n63 n82 n83
theorem n77 : ArcsMSChain.MuAssembly := MuAssembly749.muAssembly
theorem n10 : ArcsMS.MuKF := Roots748.muKF_root n26 n81 n79 n77
theorem n11 : True := Proof723.registerMvDefs
theorem n12 : True := Proof723.registerMvTargets
theorem n13 : True := Proof723.registerZsDefs
theorem n14 : True := Proof723.registerZsTargets
theorem n15 : ArcsNV.NonVacS2All := NVS2All724.nonVacS2All
theorem n16 : ArcsMSPins.Pins := Proof723.pins
theorem n17 : ArcsMSPins.KhaleOne := Proof723.khaleOne
theorem n18 : ArcsMSPins.FordHOne := Ford734.main n25
theorem n33 : ArcsMSPlan.MellinPlan := MellinWork721.plan_of n27 n28 n29 n30 n31 n32
theorem n51 : ArcsMSCore.CorePins := CorePins748.main

end AuditMS
