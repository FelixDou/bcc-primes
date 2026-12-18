import CofBands1162
import CofLive1162
import CofLowRoot1162
import CofMob1162
import DefsPinsPf1159
import Fab61Main1
import Fab61Main2
import Fab61Regroup
import Fab61RegroupOne
import Fab61UnitGamma
import Op1163Band
import Op1163MainStd
import Op1163Std
import RegisterArcL2Defs1152
import RegisterCof2Defs1152
import RegisterCountDefs1152
import RegisterDirtyDefs1152
import RegisterDirtyGen1152
import RegisterEngineB1152
import RegisterEngineDefs1152
import RegisterEngineH1152
import RegisterMsDefs1152
import RegisterMsTargets1152
import RegisterMvDefs1152
import RegisterMvTargets1152
import RegisterRegDefs1152
import RegisterRoughDefs1152
import RegisterThmCofDefs1152
import RegisterTypeIDefs1152
import RegisterZsDefs1152
import RegisterZsTargets1152
import ShPinsPf1159
import ThmCofLw1160
import ThmCofShOne1160
import ThmCofStart1160

/-!
Outside audit of ThmCof. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditTC

theorem n2 : True := ThmCofRegistration1152.registerCountDefs
theorem n3 : True := ThmCofRegistration1152.registerMsDefs
theorem n4 : True := ThmCofRegistration1152.registerMvDefs
theorem n6 : True := ThmCofRegistration1152.registerRegDefs
theorem n7 : True := ThmCofRegistration1152.registerDirtyGen
theorem n9 : True := ThmCofRegistration1152.registerEngineH
theorem n10 : True := ThmCofRegistration1152.registerMsTargets
theorem n11 : True := ThmCofRegistration1152.registerMvTargets
theorem n12 : True := ThmCofRegistration1152.registerRoughDefs
theorem n13 : True := ThmCofRegistration1152.registerDirtyDefs
theorem n14 : True := ThmCofRegistration1152.registerZsDefs
theorem n15 : True := ThmCofRegistration1152.registerEngineDefs
theorem n16 : True := ThmCofRegistration1152.registerTypeIDefs
theorem n17 : True := ThmCofRegistration1152.registerZsTargets
theorem n18 : True := ThmCofRegistration1152.registerArcL2Defs
theorem n19 : True := ThmCofRegistration1152.registerEngineB
theorem n36 : True := ThmCofRegistration1152.registerCof2Defs
theorem n38 : True := ThmCofRegistration1152.registerThmCofDefs
theorem n42 : ThmCofPlan.RegroupOne := Fab61RegroupOne.regroupOne
theorem n45 : ThmCofPlan.Regroup := Fab61Regroup.regroup_of n42
theorem n48 : ThmCofPlan.UnitGamma := Fab61UnitGamma.unitGamma
theorem n39 : ThmCof.Main1 := Fab61Main1.main1_of n45 n48
theorem n40 : ThmCofPins.DefsPins := DefsPinsPf1159.defsPins
theorem n41 : ThmCof.Main2 := Fab61Main2.main2_of n45 n48
theorem n43 : ThmCofPins.ShHigh := ShPinsPf1159.shHigh
theorem n51 : ThmCofPlan.StartToBands := CofBands1162.startToBands
theorem n53 : ThmCofPlan.MultMobType := CofMob1162.multMobType
theorem n44 : ThmCof.MainLow := CofLowRoot1162.mainLow_of n51 n53
theorem n46 : ThmCofPins.ShZero := ShPinsPf1159.shZero
theorem n55 : ThmCofPlan.StdStart := Op1163Std.stdStart
theorem n47 : ThmCof.MainStd := Op1163MainStd.mainStd_of n55
theorem n50 : ThmCofPins.ShOne := ThmCofShOne1160.main
theorem n52 : ThmCofPins.LwPin := ThmCofLw1160.main
theorem n54 : ThmCofPins.StartCons := ThmCofStart1160.main
theorem n56 : ThmCofPlan.BandNonempty := Op1163Band.bandNonempty
theorem n57 : ThmCofPlan.Live := CofLive1162.live_of n56

end AuditTC
