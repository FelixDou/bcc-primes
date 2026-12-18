import RCCoreDefs

namespace RootcountCPlan
open scoped BigOperators

def FiberEstimate : Prop := ∃ CF : ℝ, 0 ≤ CF ∧
  ∀ B : ℝ, 2 ≤ B → ∀ u S : ℕ, 1 ≤ u → Squarefree S → ∀ g0 : SL S,
  (u : ZMod S) = g0 0 0 → ∀ a2 b2 a3 b3 : ℝ,
  1 ≤ a2 → a2 ≤ b2 → b2 ≤ 16 → 0 ≤ a3 → a3 ≤ b3 → b3 ≤ 1 →
  ∀ I2 I3 : Set ℝ, Between a2 b2 I2 → Between a3 b3 I3 → I3 ⊆ Set.Ico 0 1 →
    (fiber B u S g0 I2 I3).Finite ∧
    |(Nat.card (fiber B u S g0 I2 I3) : ℝ) -
      B*(b2-a2)*(b3-a3)/(S : ℝ)^2*Rootcount.primeWeight u S| ≤
      CF*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2

end RootcountCPlan
