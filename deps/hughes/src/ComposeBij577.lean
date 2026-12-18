import EndTargets
import EndScaleId577
import EndBijRemaining577

namespace ComposeBij577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan

theorem bij (hs : ScaleId) (hc : Collapse) (hl : ListPair) : Bij := by
  intro X k L A0 ν M N σ α β n hν hY hM hN hi hη hψ hσ hα hβ hD
  unfold opSum
  calc
    _ = ∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ *
        scaleSum X k L A0 ν M N σ α β j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hs X k L A0 ν M N σ α β j hν hY hM hN hi hη hψ hσ hα hβ]
    _ = listSum X k L A0 ν M N σ α β := hc X k L A0 ν M N σ α β n hD
    _ = pairSum X k L A0 ν M N σ α β := hl X k L A0 ν M N σ α β hi

end ComposeBij577
