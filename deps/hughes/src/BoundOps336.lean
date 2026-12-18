import CleanPieces
import ClnBasic

namespace Short336
theorem boundOps : Clean.BoundOps := by
  constructor
  · intro m n _ _ A B c1 c2 hA hB
    exact Cln.isBound_sub hA hB
  · intro m n _ _ A c1 c2 hA hc
    exact Cln.isBound_mono hA hc
end Short336
