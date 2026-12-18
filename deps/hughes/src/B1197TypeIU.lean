import F993Root
import FbTau958
import SummatoryTau981
import HigherMoments981
import Coefficients981
import CofPart954
import CofRough954
import CofUnique954
import Trunc986
import FE983
import Holder981
import RC983
import AffineProgression984
import VrFactor990
import Regroup984
import ClassError984
import ClassMain984
import CofBridgeBandsOf954R2
import CofBridgeVbOf954R2
import CofSigNorm954

/-! Bundle wrapper: `CofPlan.TypeITerm` from the node `CofPlan.PrimeBounds` (--uses), with the other
14 sub-statements proved inside by the unchanged proofs of Cofactor (cof n81 and its sub-passes). -/

namespace B1197TypeIU

theorem typeI_of (hPB : CofPlan.PrimeBounds) : CofPlan.TypeITerm :=
  F993Root.typeI_direct hPB
    FbTau958.fbTau Gate981Tau.summatory_tau Gate981Mom.higher_moments
    (Gate981Coef.coefficients CofPart954.srPart (CofRough954.srRough CofPart954.srPart) CofUnique954.srUnique)
    (Trunc986.truncation Audit983FE.finiteError Gate981Holder.holder_fourth)
    Audit983.residueClasses CofAffine984.main
    (VrProof990.vrFactor CofPart954.srPart (CofRough954.srRough CofPart954.srPart) CofUnique954.srUnique)
    CofRegroup984.main CofClassErrorFinal984.main CofClassMain984.main
    CofBridgeBandsOf954R2.main CofBridgeVbOf954R2.main CofSigNorm954.sigNorm

end B1197TypeIU
