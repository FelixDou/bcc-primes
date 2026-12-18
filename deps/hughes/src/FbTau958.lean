import CofPlan
import FbBound951

namespace FbTau958

theorem fbTau : CofPlan.FbTau := by
  intro X ξ γ hdis hξ hγ N hN
  exact ReduceProbe951.fb_divisor_bound X ξ γ N hdis hξ hγ hN

end FbTau958
