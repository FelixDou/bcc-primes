import ThmCofFixture1160

namespace ThmCofShOne1160

open Finset

theorem main : ThmCofPins.ShOne := by
  classical
  constructor
  · intro X p hK hp hb ξ G ν x h
    let a0 : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i} :=
      fun i => ⟨p, by simp [Dirty.P, hb i, hp]⟩
    have ha : ∀ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}, a = a0 := by
      intro a
      funext i
      apply Subtype.ext
      have hm := (a i).property
      simpa [Dirty.P, hb i, a0] using (Finset.mem_filter.mp hm).1
    have hav : TypeI.av a0 = p := by
      simp [TypeI.av, a0, hK]
    unfold ThmCof.Sh
    rw [Finset.sum_eq_single a0]
    · simp only [hav, Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    · intro b _ hb0
      exact False.elim (hb0 (ha b))
    · simp
  · intro p
    exact ⟨ThmCofFixture1160.makeData 1 (fun _ => {p}) (fun _ => 0), rfl, fun _ => rfl⟩

end ThmCofShOne1160
