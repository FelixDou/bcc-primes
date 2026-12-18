import MertensCoreDefs

namespace MertensV3

/-- Mertens' first theorem in the real-variable form used for the bands. -/
def First : Prop :=
  CorePins ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |primeLogSum x - Real.log x| ≤ C

end MertensV3
