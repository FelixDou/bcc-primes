import RootcountDefs

namespace RootcountCPlan
open scoped BigOperators

def HarmonicGCD : Prop := ∀ m N : ℕ, 1 ≤ m →
  (∑ k ∈ Finset.Icc 1 N, (Nat.gcd k m : ℝ)/(k : ℝ)) ≤
    (m.divisors.card : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1/(k : ℝ)

end RootcountCPlan
