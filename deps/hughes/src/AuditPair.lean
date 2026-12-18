import PairGProof541
import PairCompose546
import NProof559
import PairPinsProof537
import PairPlanPinsProof
import PairIProof
import PairHPf
import PairHolPf
import LocProof557
import PairParProof553
import PairRHProof553
import VMain558
import V560BumpPf

/-!
Outside audit of Pairing. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses`, in the order of the gate's `hypotheses`.
-/
namespace AuditPair

theorem n17 : EnginePair.G := PairGProof541.G_local
theorem n20 : EnginePair.N := PairNorm559.norm_bound
theorem n22 : EnginePair.Pins537 := PairPinsProof537.pins
theorem n23 : EnginePairPlan.DefsPins := EnginePairPlanPinsProof.defsPins
theorem n25 : EnginePairPlan.I := EnginePairPlanIProof.I_holds
theorem n26 : EnginePairPlan.H := PairHPf.main
theorem n27 : EnginePairPlan.Hol := PairHolPf.hol
theorem n28 : EnginePairPlan.Loc := Loc557.loc n26 n27
theorem n29 : EnginePairPlan.Par := EnginePairPlan.par_main
theorem n32 : EnginePairPlan.RH := EnginePairPlan.rh_main
theorem n19 : EnginePair.P := PairCompose546.compose n20 n25 n26 n28 n29 n32
theorem n30 : EnginePair.NonvacV := V558.main
theorem n54 : V560.Bump := V560B.bump

end AuditPair
