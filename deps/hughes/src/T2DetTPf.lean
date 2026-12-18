import T2LiftLem

/-!
Proof of the frozen `Dirty.DetT` (node n12, `DirtyT2.lean`; the mirror of the paper line 784).

Fix the row `q = (z, G, E, λ)`. Given two columns `t₁, t₂` with nonzero entries `MSI q tₖ`, the same position,
the same `G \ G'` and the same `G' \ G`:
* `G'₁ = G'₂` (`finset_eq_of_sdiff` against `G`);
* the `Option` functions agree at every site: on `G'` both are `none`; on `G \ G'` both are forced by
 `LiftCond` (`some [z]_p` if the band is in `I`, else `none`); off `G ∪ G'` both equal `λ`.
No hypothesis on `AAA` is used.
-/

namespace Dirty
namespace P263

open Reg

theorem detT_holds : DetT := by
  intro D AAA St I q t₁ t₂ h1 h2 hz hom harr
  have L1 := lift_of_ne h1
  have L2 := lift_of_ne h2
  have hG : grp t₁.1.1 = grp t₂.1.1 := finset_eq_of_sdiff hom harr
  refine quad_ext hz hG (fun p => ?_)
  by_cases hp : p ∈ grp t₁.1.1
  · have hp2 : p ∈ grp t₂.1.1 := by rw [← hG]; exact hp
    rw [t₁.2 p hp, t₂.2 p hp2]
  · by_cases hq : p ∈ grp q.1.1
    · have m1 : p ∈ grp q.1.1 \ grp t₁.1.1 := Finset.mem_sdiff.mpr ⟨hq, hp⟩
      have m2 : p ∈ grp q.1.1 \ grp t₂.1.1 := by rw [← hom]; exact m1
      have e1 := L1.2.1 p m1
      have e2 := L2.2.1 p m2
      by_cases hb : D.band p ∈ I
      · rw [ite_eq_left hb] at e1 e2
        rw [e1, e2]
      · rw [ite_eq_right hb] at e1 e2
        rw [e1, e2]
    · have n1 : p ∉ grp q.1.1 ∪ grp t₁.1.1 := by
        rw [Finset.mem_union]
        exact fun h => h.elim hq hp
      have n2 : p ∉ grp q.1.1 ∪ grp t₂.1.1 := by
        rw [← hG]
        exact n1
      rw [← L1.1 p n1, ← L2.1 p n2]

end P263
end Dirty
