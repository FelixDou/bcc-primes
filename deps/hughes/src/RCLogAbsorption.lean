import RootcountDefs

namespace RootcountCPlan
open scoped BigOperators

def LogAbsorption : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
  (2+Real.log x)^2 ≤ C*x^(1/25 : ℝ)

end RootcountCPlan
