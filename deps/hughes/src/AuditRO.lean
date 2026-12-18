import AsmDE933
import ConvIdP919
import CorePinsProof
import Correction380
import CorrectionBoundProof
import FactorialProof
import FirstProof
import Legendre380
import LogBound932
import MuCauchyProof927
import MuElem929
import MuLog929
import MuLogOverN932
import MuOverN932
import MuSum929
import N20Main
import NonVacProof923
import PinCZ922
import PinOne922
import PinSmallU922
import PinZero922
import PrimeBoundsP925
import RoughMain928
import RoughMainA928
import TailProof934
import UMassP926
import UPinsP919
import UProdP931
import UProdTruncP931
import VPProof923
import VsumPinsProof

/-!
Outside audit of Rough. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditRO

theorem n26 : RoughPlan.UPins := P919U.upins
theorem n27 : RoughPlan.ConvId := P919C.convid_of n26
theorem n18 : MertensV3.CorePins := MertensV3.corePins
theorem n20 : MertensV3.FactorialBounds := MertensV3.factorialBounds_of n18
theorem n21 : MertensV3.CorrectionPins := MertensV3.correctionPins_of n18
theorem n22 : MertensV3.LegendreComparison := MertensV3.legendreComparison_of n21
theorem n23 : MertensV3.CorrectionBound := MertensV3.correctionBound_of n21
theorem n19 : MertensV3.First := MertensV3.first_of n20 n22 n23
theorem n16 : Band.VsumPins := Band.vsumPins
theorem n24 : MertensV3.PartialSummation := MertensV3.Transfer.partialSummation n18 n16
theorem n28 : RoughPlan.PrimeBounds := P925.primeBounds_of n19 n24 n23
theorem n29 : RoughPlan.UMass := P926.umass_of n26 n28
theorem n30 : RoughPlan.MuElem := MuElem929.main
theorem n31 : RoughPlan.MuCauchy := MuCauchy927.muCauchy
theorem n33 : RoughPlan.MuLogSum := MuLog929.muLogSum n31 n28
theorem n13 : RoughPins.VPtoPNT := VPProof923.vp_to_pnt
theorem n35 : RoughPlan.MuLogOverN := MuLogOverN932.main n31 n33 n13
theorem n36 : RoughPlan.LogBound := LogBound932.main n35
theorem n38 : RoughPlan.Tail := TailProof934.main n29 n30 n36
theorem n41 : RoughPlan.AsmD := AsmDE933.asmD_of n27 n29 n38
theorem n39 : RoughPlan.UProd := P931.uprod_of n26
theorem n40 : RoughPlan.UProdTrunc := P931T.uprodtrunc_of n39 n29
theorem n42 : RoughPlan.AsmE := AsmDE933.asmE_of n27 n29 n38 n40
theorem n32 : RoughPlan.MuSum0 := MuSum929.muSum0 n31
theorem n34 : RoughPlan.MuOverN := MuOverN932.main n31 n32 n13
theorem n5 : Rough.Main := RoughRoot928.main n41 n42 n34 n35 n13
theorem n7 : Rough.MainA := RoughRoot928.mainA n41 n42 n34 n35
theorem n9 : RoughPins.RZOne := PinOne922.rzOne
theorem n10 : RoughPins.RZZero := PinZero922.rzZero
theorem n11 : RoughPins.SmallU := PinSmallU922.smallU
theorem n12 : RoughPins.CZPins := PinCZ922.czPins
theorem n14 : RoughPins.NonVac := NonVacProof923.non_vacuity

end AuditRO
