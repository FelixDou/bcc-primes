import MsInvLParts

/-!
unit. Proof of the frozen `ArcsMSInvL.BCcentre` (node n69, the paper line 861):
Mathlib's `Complex.borelCaratheodory_zero` (centre `0`) moved to centre `c` by the translation
`w ↦ w + c`.
-/

namespace ArcsMSInvLBC737

open Complex Metric

theorem bcCentre : ArcsMSInvL.BCcentre := by
  intro f c R M hR hM hf hre hc z hz
  -- the translate `h w = f (w + c)` on the ball of centre `0`
  have hmem : ∀ w : ℂ, w ∈ ball (0 : ℂ) R → w + c ∈ ball c R := by
    intro w hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    simpa [mem_ball, dist_eq_norm] using hw
  have hd : DifferentiableOn ℂ (fun w => f (w + c)) (ball (0 : ℂ) R) :=
    hf.comp (differentiableOn_id.add_const c) (fun w hw => hmem w hw)
  have hmaps : Set.MapsTo (fun w => f (w + c)) (ball (0 : ℂ) R) {w | w.re ≤ M} :=
    fun w hw => hre (w + c) (hmem w hw)
  have hz0 : z - c ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_eq_norm, sub_zero]
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have h0 : (fun w => f (w + c)) 0 = 0 := by simpa using hc
  have key := Complex.borelCaratheodory_zero hM hd hmaps hR hz0 h0
  simpa only [sub_add_cancel] using key

end ArcsMSInvLBC737
