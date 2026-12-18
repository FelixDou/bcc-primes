import RootcountDefs

namespace RootcountCPlan
open scoped BigOperators

def PointwiseK : Prop := ∀ (m : ℕ) [NeZero m], 1 ≤ m → ∀ h k : ℤ,
  ‖Kl m h k‖^4 ≤ 2*(tau3 m : ℝ)^2*(m : ℝ)^3*(Nat.gcd (Int.gcd h k) m : ℝ)

end RootcountCPlan
