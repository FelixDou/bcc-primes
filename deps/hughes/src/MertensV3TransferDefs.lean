import VsumDefs
import MertensFirstDefs

namespace MertensV3

/-- Mertens' first theorem implies a band estimate uniform in c >= 1. -/
def PartialSummation : Prop :=
  Band.VsumPins ∧ CorePins ∧
  (First → ∃ C : ℝ, 0 ≤ C ∧
    ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ C / w)

end MertensV3
