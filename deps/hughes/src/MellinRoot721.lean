import MsPlan

namespace MellinWork721

theorem mellin_of
    (hscale : ArcsMSPlan.Scale)
    (hpart : ArcsMSPlan.PartSum)
    (hharm : ArcsMSPlan.SmoothHarm)
    (hfactor : ArcsMSPlan.Factor)
    (hrankin : ArcsMSPlan.Rankin)
    (hassembly : ArcsMSPlan.Assembly) : ArcsMS.Mellin := by
  intro hmstt
  exact hassembly (hpart (hscale hmstt)) hharm hfactor hrankin

end MellinWork721
