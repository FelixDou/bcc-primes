import Cof2VrRoot
import VrFactor1105
import VrSum1105
import EulerMain1105
import VrF1106W1a
import VrF1106W2
import VrF1106Mod
import Inv1109
import Cond1109
import SmL1109
import CZ1109
import ST1109
import W2D1109
import Fb1109

/-!
# End1109: an end-to-end LOCAL check that the local proofs of the VrMain split compose

Not for the gate (the gate takes each piece separately with `--uses`). This file only checks that every
piece of the split n128 of `Cof2Plan.VrMain` (n52) now has a local proof and that they fit together with no
hypothesis left: leaves (this issue, VrFactor/EulerEP), the four top pieces (VrSum, the component pieces) and the root `Cof2VrRoot.vrMain`.
-/

namespace End1109

theorem vrMain_local : Cof2Plan.VrMain :=
  Cof2VrRoot.vrMain
    (VrSum1105.vrSum Fb1109.fbMoment Cond1109.condCount)
    (VrF1106.vrW1aPt VrFactor1105.vrFactor (SmL1109.smoothL1 Inv1109.invTotient))
    (VrF1106.vrW2Pt VrFactor1105.vrFactor (SmL1109.smoothL1 Inv1109.invTotient)
      (W2D1109.w2Defect Inv1109.invTotient))
    (VrF1106.vrW1modPt VrFactor1105.vrFactor (CZ1109.czPoly Inv1109.invTotient)
      (ST1109.smoothTail (CZ1109.czPoly Inv1109.invTotient)) EulerMain1105.eulerEP)

end End1109
