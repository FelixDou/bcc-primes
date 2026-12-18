import BoxRootL2
import BoxB1AlgebraProof
import BoxB1TransportProof
import L2BoxProof
import MainB3
import SumB3
import GramBound298
import B2Root
import B2ColRoot
import B2RowMirror
import CountLineProof
import Weight314Main
import B2ColReducePf
import BoxPinsProof
import BoxNonVacProof
import PinsB3
import B2NonVacPf
import PinsReviewB2

/-!
Outside audit of Box, part 1: the module's closed chain composed outside the gate. Every term
below is a proof the gate accepted, applied to the proofs of the nodes it was checked with (`--uses`, in the
recorded order). Nothing is assumed.
-/

namespace AuditBox

-- B1 (n9) from n31, n34, n35
theorem detIdentity : BoxPieces.DetIdentity := BoxPieces.detIdentity
theorem stripTransport : BoxPieces.StripTransport := BoxPieces.stripTransport
theorem l2 : L2.Main := L2.main
theorem b1 : Box.B1 := BoxRootL2.root detIdentity stripTransport l2

-- B3 (n15) from n13, n14
theorem sumBound : BoxB3.SumBound := BoxB3.sumBound
theorem gramBound : BoxB3.GramBound := BoxB3.gramBound_proof
theorem b3 : BoxB3.Main := BoxB3.main_of sumBound gramBound

-- B2 (n25) from n23, n24; n23 from n42, n43, n44; n24 from n23
theorem countLine : B2Pieces.CountLine := CountLineProof.main
theorem weightBound : B2Pieces.WeightBound := B2Weight314.main
theorem colReduce : B2Pieces.ColReduce := B2Pieces.ColReducePf.colReduce
theorem b2Col : BoxB2.B2Col := B2Pieces.ColRoot.b2Col countLine weightBound colReduce
theorem b2Row : BoxB2.B2Row := B2Pieces.RowMirror.b2Row b2Col
theorem b2 : BoxB2.B2 := BoxB2.b2_of_halves b2Col b2Row

-- pins and non-vacuity (n7, n10, n16, n26, n27)
theorem defsPins : Box.DefsPins := Box.defsPins
theorem b1NonVac : Box.B1NonVac := Box.b1NonVac
theorem b3NonVac : BoxB3.NonVac := BoxB3.nonVac
theorem b2NonVac : BoxB2.B2NonVac := Dirty.T4nv.B2nv.b2NonVac
theorem b2Pins : BoxB2.B2Pins := BoxB2.reviewed_pins

theorem all : Box.B1 ∧ BoxB2.B2 ∧ BoxB3.Main ∧ Box.DefsPins ∧ Box.B1NonVac ∧ BoxB3.NonVac ∧
    BoxB2.B2NonVac ∧ BoxB2.B2Pins :=
  ⟨b1, b2, b3, defsPins, b1NonVac, b3NonVac, b2NonVac, b2Pins⟩

end AuditBox
