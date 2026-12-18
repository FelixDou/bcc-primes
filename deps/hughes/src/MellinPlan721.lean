import MsPlan

namespace MellinWork721

theorem plan_of
    (hScale : ArcsMSPlan.Scale)
    (hPartSum : ArcsMSPlan.PartSum)
    (hSmoothHarm : ArcsMSPlan.SmoothHarm)
    (hFactor : ArcsMSPlan.Factor)
    (hRankin : ArcsMSPlan.Rankin)
    (hAssembly : ArcsMSPlan.Assembly) : ArcsMSPlan.MellinPlan :=
  ⟨hScale, hPartSum, hSmoothHarm, hFactor, hRankin, hAssembly⟩

end MellinWork721
