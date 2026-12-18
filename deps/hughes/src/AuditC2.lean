import AstraDefsPins1094
import AstraGridPins1094
import Cof2PrimeBounds1086
import Cof2RegShare1086N19
import Cof2RegShare1086N20
import Cof2RegShare1086N22
import Cof2RegShare1086N24
import Cof2RegShare1086N25
import Cof2RegShare1086N26
import CofPlanPins1079
import CofTIIPins1079
import CorePinsProof
import Correction380
import CorrectionBoundProof
import End1109
import FactorialProof
import FirstProof
import Legendre380
import N20Main
import PinPfLw21
import PinPfLw35
import PinPfLw36
import PinPfNonneg
import PinPfRough
import PinPfSum5
import Pins1093Main
import Pins1093WMain
import PlanPins1079
import PrimePower1087
import Reg1077N10
import Reg1077N11
import Reg1077N12
import Reg1077N13
import Reg1077N14
import Reg1077N15
import Reg1077N17
import Reg1077N2
import Reg1077N3
import Reg1077N32
import Reg1077N34
import Reg1077N4
import Reg1077N5
import Reg1077N7
import Reg1077N8
import Reg1077N9
import Reg1104N18
import RegF1101N27
import RegF1101N28
import RegF1101N29
import RegF1101N30
import RegF1101N31
import RegF1101N33
import RegMsDefs1073
import Rev1107Full
import Root382
import Root39P1100
import T12CL1100
import T12N49P1100
import T3Packet1104
import T3Strip1099
import T3Tau1099
import Trunc1085
import Vaughan1079
import VsumPinsProof

/-!
Outside audit of Cofactor2. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditC2

theorem n2 : True := Reg1077.reg_n2
theorem n3 : True := Reg1077.reg_n3
theorem n4 : True := Reg1077.reg_n4
theorem n5 : True := Reg1077.reg_n5
theorem n7 : True := Reg1077.reg_n7
theorem n8 : True := Reg1077.reg_n8
theorem n9 : True := Reg1077.reg_n9
theorem n10 : True := Reg1077.reg_n10
theorem n11 : True := Reg1077.reg_n11
theorem n12 : True := Reg1077.reg_n12
theorem n13 : True := Reg1077.reg_n13
theorem n14 : True := Reg1077.reg_n14
theorem n15 : True := Reg1077.reg_n15
theorem n17 : True := Reg1077.reg_n17
theorem n18 : True := Reg1104.reg_n18
theorem n19 : True := Cof2RegShare1086.reg_n19
theorem n20 : True := Cof2RegShare1086.reg_n20
theorem n22 : True := Cof2RegShare1086.reg_n22
theorem n23 : True := RegMsDefs1073.reg
theorem n24 : True := Cof2RegShare1086.reg_n24
theorem n25 : True := Cof2RegShare1086.reg_n25
theorem n26 : True := Cof2RegShare1086.reg_n26
theorem n27 : True := RegF1101.reg_n27
theorem n28 : True := RegF1101.reg_n28
theorem n29 : True := RegF1101.reg_n29
theorem n30 : True := RegF1101.reg_n30
theorem n31 : True := RegF1101.reg_n31
theorem n32 : True := Reg1077.reg_n32
theorem n33 : True := RegF1101.reg_n33
theorem n34 : True := Reg1077.reg_n34
theorem n36 : Cof2Pins.Lw21 := PinPfLw21.lw21
theorem n37 : Cof2Plan.Vaughan := Vaughan1079.main
theorem n58 : Cof2Plan.PrimePower := PrimePower1087.primePower
theorem n62 : Cof2PlanB.ModelTypeI := Trunc1085.modelTypeI
theorem n60 : Cof2Plan.T12Trunc := Trunc1085.t12Trunc
theorem n47 : Cof2Plan.T3Engine := CofT3Packet1104.t3engine
theorem n59 : MertensV3.CorePins := MertensV3.corePins
theorem n63 : MertensV3.FactorialBounds := MertensV3.factorialBounds_of n59
theorem n65 : MertensV3.CorrectionPins := MertensV3.correctionPins_of n59
theorem n68 : MertensV3.LegendreComparison := MertensV3.legendreComparison_of n65
theorem n69 : MertensV3.CorrectionBound := MertensV3.correctionBound_of n65
theorem n61 : MertensV3.First := MertensV3.first_of n63 n68 n69
theorem n55 : Band.VsumPins := Band.vsumPins
theorem n70 : MertensV3.PartialSummation := MertensV3.Transfer.partialSummation n59 n55
theorem n54 : Cof2Plan.PrimeBounds := Cof2PrimeBounds1086.primeBounds n61 n70
theorem n49 : Cof2Plan.T12TypeI := Cof2T12N49P1100.t12typeI n54
theorem n52 : Cof2Plan.VrMain := End1109.vrMain_local
theorem n39 : Cof2.Main := Cof2Root39P1100.main n37 n58 n62 n60 n47 n49 n52
theorem n40 : Cof2Pins.Lw35 := PinPfLw35.lw35
theorem n44 : Cof2Live1063.Nonvacuity := Rev1107.nonvacuity
theorem n45 : Cof2Pins.Lw36 := PinPfLw36.lw36
theorem n48 : Cof2Pins.LwNonneg := PinPfNonneg.nonneg
theorem n51 : Cof2Pins.LwRough := PinPfRough.rough
theorem n53 : Cof2Pins.LwSum5 := PinPfSum5.sum5
theorem n57 : Cof2Pins.DefsPins := AstraDefsPins1094.defsPins
theorem n67 : Cof2Plan.PlanPins := Vaughan1079.plan_pins
theorem n71 : MertensV3.V3 := MertensV3.root382 n61 n70
theorem n89 : CofPlan.PlanPins := CofPlanPins1079.main
theorem n91 : Cof2T3.T3Tau := CofT3Tau1099.tau
theorem n93 : Cof2T12.T12Classes := Cof2T12P1100.t12Classes
theorem n94 : CofTII.DefPins := CofTIIPins1079.main
theorem n99 : Cof2PlanPins2.PlanDefsPins := Pins1093.planDefsPins
theorem n104 : Cof2T3.T3Strip := CofT3Strip1099.strip n91
theorem n109 : Cof2T3.GridPins := AstraGridPins1094.gridPins
theorem n132 : Cof2PlanWeightPins1081.PlanWeightPins := Pins1093.planWeightPins

end AuditC2
