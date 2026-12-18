import Reduce958
import TauMoment958

namespace ReduceBundled958

theorem reduce (hPrime : CofPlan.PrimeBounds) (hFb : CofPlan.FbTau)
    (hBands : CofBridge.BandsOf) : CofPlan.Reduce :=
  Reduce958.reduce hPrime hFb TauMoment958.tauMoment hBands

end ReduceBundled958
