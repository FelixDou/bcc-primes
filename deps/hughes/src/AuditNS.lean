import B1197Prime
import B1197ReduceU
import B1197SplitU
import B1197TypeIU
import F982Arith
import NSAsm1191
import NSCut1191
import NSFull1191
import NSMom1191
import NSRoot1191
import NSShortW1201
import NSTailSum1201
import NSTarget1201
import NSWX1191
import PinMain1192
import PinTau1192
import PinWX1192
import RegisterCofDefs1190
import RegisterCofPlan1190
import RegisterNoShiuDefs1190
import RoughIdentity958

/-!
Outside audit of NoShiu. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditNS

theorem n29 : True := NoShiuRegistration.registerCofDefs
theorem n30 : True := NoShiuRegistration.registerNoShiuDefs
theorem n31 : True := NoShiuRegistration.registerCofPlan
theorem n33 : NoShiuPins.MainImp := PinMain1192.main_imp
theorem n35 : NoShiuPins.WXValues := PinWX1192.wx_values
theorem n37 : NoShiuPins.Tau3Values := PinTau1192.tau3_values
theorem n41 : NoShiuPlan.WXTau := NSWX1191.wxTau
theorem n55 : NoShiuPlan.Root := NSRoot1191.root
theorem n85 : CofPlan.PrimeBounds := B1197Prime.primeBounds
theorem n72 : CofPlan.Reduce := B1197ReduceU.reduce_of n85
theorem n76 : CofPlan.RoughIdentity := RoughIdentity958.roughIdentity
theorem n74 : CofPlan.Split := B1197SplitU.split_of n76
theorem n75 : CofPlan.TypeITerm := B1197TypeIU.typeI_of n85
theorem n78 : CofTII.SmoothMultiplier := F982Arith.smoothMultiplier
theorem n44 : NoShiuPlan.Moments := NSMom1191.moments
theorem n53 : NoShiuPlan.ShortRange := NSShortW1201.shortRange_from n41 n44
theorem n54 : NoShiuPlan.CutOffNS := NSCut1191.cutoffNS_of n53
theorem n47 : NoShiuPlan.FullRange := NSFull1191.fullRange_of n41 n44
theorem n49 : NoShiuPlan.BandTailNS := NSTailSum1201.bandTailNS_from n47
theorem n50 : NoShiuPlan.TypeIITermNS := NSAsm1191.typeIITermNS n78 n54 n49 n76
theorem n42 : NoShiu.Main := NSTarget1201.target_of n55 n72 n74 n75 n50

end AuditNS
