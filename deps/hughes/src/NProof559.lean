import NStates559

set_option backward.isDefEq.respectTransparency false
namespace PairNorm559
open Reg Count Dirty Engine EngineRoot EnginePair Finset
open Classical

/-- The frozen norm bound, with the sharp absolute constant. -/
theorem norm_bound : EnginePair.N := by
  refine ⟨32,?_⟩
  intro X A B S f hA hB hinj hf
  have hs : (∑ x : AState X A B, ‖f x‖^2) ≤
      (Fintype.card (AState X A B) : ℝ) * S^2 := by
    calc (∑ x : AState X A B, ‖f x‖^2) ≤ ∑ _x : AState X A B, S^2 :=
        sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      _ = _ := by simp
  calc normStar X f ≤ C (setup X)^2 *
        ((Fintype.card (AState X A B) : ℝ) * S^2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = (C (setup X)^2 * (Fintype.card (AState X A B) : ℝ))*S^2 := by ring
    _ ≤ (32*A*B)*S^2 := mul_le_mul_of_nonneg_right
      (norm_card_bound X A B hA hB hinj) (sq_nonneg _)

end PairNorm559
