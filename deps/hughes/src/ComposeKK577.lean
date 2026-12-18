import EndCmpReal
import EndKKConj577

namespace ComposeKK577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan

theorem kk (hr : CmpNuReal) : KKConj := by
  unfold CmpNuReal at hr
  intro X k L A0 ν A B x y
  unfold KK kNuRaw kNuComp PsiRawNu PsiCompNu
  split_ifs <;> simp [map_sub, map_mul, hr]

end ComposeKK577
