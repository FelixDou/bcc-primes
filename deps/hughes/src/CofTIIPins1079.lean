import CofTIIDefs

namespace CofTIIPins1079
open CofTII

lemma main : CofTII.DefPins := by
  unfold CofTII.DefPins
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ
    norm_num [Gam]
  · intro f
    norm_num [dmask]
  · intro g
    norm_num [Gs]
  · norm_num [gM]
  · have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    norm_num [gq, hlog]
  · intro x κ G
    constructor <;> rfl
  · intro x κ H
    constructor
    · simp [Bcf, CofPlan.eR, CofPlan.eU]
    · rfl

end CofTIIPins1079
