import ArcIntRoot824
import Fold812Pins
import FoldAsm811
import FoldAssembly810
import FoldBlFactor810
import FoldBlSup810
import FoldFit810
import FoldFitRoot806
import FoldGHat810
import FoldKDeriv806
import FoldKerGate806
import FoldKerRoot806
import FoldMain811
import FoldNVBMain811
import FoldPieces810
import FoldRootOf810
import FoldTail811
import FoldUniformGate810

/-!
Outside audit of ArcRed. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditAR

theorem n75 : ArcsFold.ArcsMJ.GHat := FoldGHat810.ghat
theorem n76 : ArcsFold.ArcsMJ.BlFactor := FoldProof810.blFactor
theorem n78 : ArcsFold.ArcsMJ.Pieces := FoldProof810.pieces
theorem n83 : ArcsFold.ArcsMJ.ArcL2BAssembly := FoldAssembly810.assembly
theorem n70 : ArcsFold.ArcsMJ.ArcL2B := FoldRoot810.arcl2b_of n75 n76 n78 n83
theorem n79 : ArcsFold.ArcsMJ.KDeriv := FoldKerMixed806.kDeriv
theorem n84 : ArcsFold.ArcsMJ.KerInvAssembly := FoldKerGate806.assembly
theorem n72 : ArcsFold.ArcsMJ.KerInv := FoldKerRoot806.kerInv_of n79 n84
theorem n87 : ArcsFold.ArcsMJ.ArcIntAssembly := ArcIntFold811.arcIntAssembly
theorem n77 : ArcsFold.ArcsMJ.BlSup := FoldSup810.blSup
theorem n80 : ArcsFold.ArcsMJ.ArcIntTail := ArcIntFold811.arcIntTail
theorem n81 : ArcsFold.ArcsMJ.ArcIntMain := ArcIntFold811.arcIntMain
theorem n71 : ArcsFold.ArcsMJ.ArcInt := ArcIntRoot824.arcInt_of_parts n87 n77 n80 n81
theorem n73 : ArcsFold.ArcsMJ.NonVacB := NVBFold811.nonVacB
theorem n74 : ArcsFold.ArcsMJPins.Pins := Fold812Pins.pins
theorem n88 : ArcsFold.ArcsMJ.FitAssembly := FoldFit810.fitAssembly
theorem n82 : ArcsFold.ArcsMJ.ArcIntFit := FoldFitRoot806.fit_of n79 n84 n88
theorem n94 : ArcsFold.ArcsMJ.UniformFit := FoldUniformGate810.uniformFit_of n82

end AuditAR
