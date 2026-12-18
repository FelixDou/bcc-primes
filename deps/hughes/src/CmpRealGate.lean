import EndCmpReal
import CmpRealReview

/-! Gate proof of n30: `EngineEnd.CmpNuReal`, from the review lemma `CmpRealReview.cmpNu_real`
(file CmpRealReview.lean, which imports only the frozen `EngineDefs`). -/

namespace CmpRealGate

theorem cmpNuReal : EngineEnd.CmpNuReal := CmpRealReview.cmpNu_real

end CmpRealGate
