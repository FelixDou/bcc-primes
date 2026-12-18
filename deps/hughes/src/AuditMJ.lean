import ArcPoint839
import GateArcParam840
import GateNonEmpty840
import GateQMajInt840
import Kernel841
import MajFoldAssembly847
import MajFoldRoot845
import Op844AdmC
import Op844AdmS
import Op844Char
import Op844Sig
import PinsRest834
import S0Proof843

/-!
Outside audit of MajArcs. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditMJ

theorem n24 : ArcsFold.ArcsMJ.ArcParam := ArcsFold.Gate840A.arcParam_holds
theorem n26 : ArcsFold.ArcsMJ.QMajIntegral := ArcsFold.Gate840Q.qMajIntegral_holds
theorem n27 : ArcsFold.ArcsMJ.S0Split := S0Gate843.main
theorem n28 : ArcsFold.ArcsMJ.CharExpand := Op844Char.charExpand
theorem n29 : ArcsFold.ArcsMJ.SigChar := Op844Sig.sigChar
theorem n30 : ArcsFold.ArcsMJ.AdmConj := Op844AdmC.admConj
theorem n31 : ArcsFold.ArcsMJ.AdmSupport := Op844AdmS.admSupport
theorem n32 : ArcsFold.ArcsMJ.KernelSum := FrozenKernel841.kernelSum
theorem n34 : ArcsFold.ArcsMJ.ArcPoint := ArcPointGate839.ArcPoint.arcPoint
theorem n36 : ArcsFold.ArcsMJ.MajAssembly := MajFoldAssembly847.majAssembly
theorem n12 : ArcsFold.ArcsMJ.Maj := MajFoldRoot845.root_of n24 n26 n27 n28 n29 n30 n31 n32 n34 n36
theorem n16 : ArcsFold.MajFoldPins.Pins := ArcsFold.MajFoldPinsProof834.pins
theorem n37 : ArcsFold.ArcsMJ.ArcsNonEmpty := ArcsFold.Gate840N.arcsNonEmpty_holds

end AuditMJ
