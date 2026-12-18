import FundLemmaWeightAssembly
import FundLemmaWeightTail

namespace FundLemmaWeight

open FundLemmaPlan

theorem scalar_tail : FundLemmaWeightAssembly.ScalarTail := by
  intro S b t _ _ hS
  have hmin : ∀ n ∈ S, 2 ≤ n ∧ t < (n : ℝ) := by
    intro n hn
    exact ⟨(hS n hn).1, (hS n hn).2.2⟩
  simpa only [decay, FundLemmaWeightTail.a] using
    FundLemmaWeightTail.all_integer_tail S t hmin

theorem lower_of (h16 : MainTermIdentity) (h17 : Localisation)
    (h18 : OneDepthBound) : LowerWeight :=
  FundLemmaWeightAssembly.lower_from_tail h16 h17 h18 scalar_tail

theorem upper_of (h16 : MainTermIdentity) (h17 : Localisation)
    (h18 : OneDepthBound) : UpperWeight :=
  FundLemmaWeightAssembly.upper_from_tail h16 h17 h18 scalar_tail

end FundLemmaWeight
