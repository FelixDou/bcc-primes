import VsumDefs
import MertensCoreDefs

namespace MertensV3

/-- The stage's binding V3 target, with both sets of closed semantic pins. -/
def V3 : Prop :=
  Band.VsumPins ∧ CorePins ∧
  ∀ c : ℝ, 1 < c → ∀ eps : ℝ, 0 < eps →
    ∃ W0 : ℝ, ∀ w : ℝ, W0 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ eps

end MertensV3
