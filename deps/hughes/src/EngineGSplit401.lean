import EngineGParts

/-!
# Proof of `EngineGParts.SplitG` (n28): `∑_G u_G = bu` and `∑_G ‖u_G‖² = ‖bu‖²`

Each register vector `x` has exactly one list, `grp x.1.1`, and it is a list (`x.1.1` is a state),
so at `x` exactly one term of each sum survives.
-/

namespace EngineGSplit401

open Reg Matrix Engine

theorem splitG : EngineGParts.SplitG := by
  intro D
  have hmem : ∀ x : RegBasis D, grp x.1.1 ∈ Finset.univ.filter (IsG D) := fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.1.2⟩
  refine ⟨?_, ?_⟩
  · funext x
    rw [Finset.sum_apply]
    simp only [uG]
    rw [Finset.sum_ite_eq, if_pos (hmem x)]
  · unfold normSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h : ∀ G : Finset D.S,
        ‖uG D G x‖ ^ 2 = if grp x.1.1 = G then ‖bu D x‖ ^ 2 else 0 := by
      intro G
      simp only [uG]
      split_ifs <;> simp
    simp only [h]
    rw [Finset.sum_ite_eq, if_pos (hmem x)]

end EngineGSplit401
