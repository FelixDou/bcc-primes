import PrimeBounds958
import FirstProof
import FactorialProof
import Correction380
import Legendre380
import CorrectionBoundProof
import CorePinsProof
import VsumPinsProof
import N20Main

/-! Bundle wrapper: `CofPlan.PrimeBounds` outright from the unchanged proofs of Cofactor
(cof n70 PrimeBounds958 and the eight Mertens passes cof n37-n44). No new mathematics: composition only. -/

namespace B1197Prime

theorem primeBounds : CofPlan.PrimeBounds :=
  PrimeBounds958.primeBounds
    (MertensV3.first_of (MertensV3.factorialBounds_of MertensV3.corePins)
      (MertensV3.legendreComparison_of (MertensV3.correctionPins_of MertensV3.corePins))
      (MertensV3.correctionBound_of (MertensV3.correctionPins_of MertensV3.corePins)))
    (MertensV3.Transfer.partialSummation MertensV3.corePins Band.vsumPins)

end B1197Prime
