import RootEdgeBadSplit487

namespace RootEdgeProof509
open Reg Count Dirty Engine EngineRoot RootEdge487

theorem badSplit : BadSplit := by
  classical
  intro X k L A0 ν A B comp
  have reverse (s t : AState X A B) :
      arithK X k L A0 ν A B comp true s t =
        arithK X k L A0 ν A B comp false t s := by
    cases comp <;> rfl
  have transpose :
      (∑ s : AState X A B, ∑ t : AState X A B,
        ‖arithK X k L A0 ν A B comp true s t‖ *
          (if GoodA X k ν (posA s) (grpA s) then (0 : ℝ) else 1)) =
      ∑ s : AState X A B, ∑ t : AState X A B,
        ‖arithK X k L A0 ν A B comp false s t‖ *
          (if GoodA X k ν (posA t) (grpA t) then (0 : ℝ) else 1) := by
    simp_rw [reverse]
    exact Finset.sum_comm
  unfold edgeMass oneMass
  rw [transpose, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  by_cases hs : GoodA X k ν (posA s) (grpA s) <;>
    by_cases ht : GoodA X k ν (posA t) (grpA t) <;>
    simp [badPair, hs, ht, norm_nonneg]

end RootEdgeProof509
