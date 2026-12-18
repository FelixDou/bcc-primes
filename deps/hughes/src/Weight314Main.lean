import Weight314Bound

namespace B2Weight314
open Reg Count Dirty
noncomputable section
open Classical
set_option maxHeartbeats 800000

/-- A sum is independent of the chosen Fintype enumeration. The instances are explicit data. -/
theorem sum_instances {α : Type} (F G : Fintype α) (f g : α → ℝ)
    (h : ∀ a, f a = g a) :
    @Finset.sum α ℝ _ (@Finset.univ α F) f =
      @Finset.sum α ℝ _ (@Finset.univ α G) g := by
  cases Subsingleton.elim F G
  exact Finset.sum_congr rfl (fun a _ => h a)

theorem main : B2Pieces.WeightBound := by
  intro X v0 B I E t hv0 hv hE hI
  have hmass (i : Fin (setup X).K) :
      (∑ p : {p : (setup X).S // (setup X).band p = i}, nu (setup X) p.1) ≤ 1 := by
    convert mass_one_band X i using 1
    refine sum_instances _ _ _ _ ?_
    intro p
    rfl
  have hbound := weight_bound (setup X) v0 B I E t hv0 hv hE hI
    (nu_nonneg X) hmass
  convert hbound using 1
  · refine sum_instances _ _ _ _ ?_
    intro c
    rfl
  · rfl

end
end B2Weight314
