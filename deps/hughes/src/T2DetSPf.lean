import T2LiftLem

/-!
Proof of the frozen `Dirty.DetS` (node n11, `DirtyT2.lean`; the paper line 784, "these data determine s").

Fix the column `q' = (z', G', E', λ')`. A nonzero entry `MSI q q'` satisfies `LiftCond` (`lift_of_ne`).
Given two rows `q₁, q₂` with nonzero entries, the same position, the same `G' \ G` and the same `G \ G'`:
* `G₁ = G₂` (`finset_eq_of_sdiff`: on `G'` membership is read off `G' \ G`, off `G'` off `G \ G'`);
* the `Option` functions agree at every site: on `G` both are `none`; on `G' \ G` both are forced by
 `LiftCond` (`some [z']_p` if the band is in `St`, else `none`); off `G ∪ G'` both equal `λ'`.
No hypothesis on `AAA` is used.
-/

namespace Dirty
namespace P263

open Reg

theorem detS_holds : DetS := by
  intro D AAA St I q₁ q₂ q' h1 h2 hz hom harr
  have L1 := lift_of_ne h1
  have L2 := lift_of_ne h2
  have hG : grp q₁.1.1 = grp q₂.1.1 := finset_eq_of_sdiff hom harr
  refine quad_ext hz hG (fun p => ?_)
  by_cases hp : p ∈ grp q₁.1.1
  · have hp2 : p ∈ grp q₂.1.1 := by rw [← hG]; exact hp
    rw [q₁.2 p hp, q₂.2 p hp2]
  · by_cases hp' : p ∈ grp q'.1.1
    · have m1 : p ∈ grp q'.1.1 \ grp q₁.1.1 := Finset.mem_sdiff.mpr ⟨hp', hp⟩
      have m2 : p ∈ grp q'.1.1 \ grp q₂.1.1 := by rw [← hom]; exact m1
      have e1 := L1.2.2 p m1
      have e2 := L2.2.2 p m2
      by_cases hb : D.band p ∈ St
      · rw [ite_eq_left hb] at e1 e2
        rw [e1, e2]
      · rw [ite_eq_right hb] at e1 e2
        rw [e1, e2]
    · have n1 : p ∉ grp q₁.1.1 ∪ grp q'.1.1 := by
        rw [Finset.mem_union]
        exact fun h => h.elim hp hp'
      have n2 : p ∉ grp q₂.1.1 ∪ grp q'.1.1 := by
        rw [← hG]
        exact n1
      rw [L1.1 p n1, L2.1 p n2]

end P263
end Dirty
