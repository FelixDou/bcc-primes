import RCCoreDefs

namespace RootcountCPlan
open scoped BigOperators

def OrderedC : Prop := ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ D : Data, D.A ≤ D.B →
  (roots D).Finite ∧ |(Nat.card (roots D) : ℝ)-mainTerm D| ≤ C0*errorScale D

end RootcountCPlan
