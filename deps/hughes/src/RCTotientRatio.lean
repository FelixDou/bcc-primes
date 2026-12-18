import RootcountDefs

namespace RootcountCPlan
open scoped BigOperators

def TotientRatio : Prop := ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → n ∣ m →
  (n : ℝ) ≤ (Nat.totient n : ℝ)*(tau3 m : ℝ)

end RootcountCPlan
