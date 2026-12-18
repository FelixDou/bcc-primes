import APReconstruct839
import APRoot839

namespace ArcPointGate839.ArcPoint
open ArcsFold.ArcsMJ

/-- The actual named ArcPoint of MajFoldPlan, proof packaged for the n34 Lean gate. -/
theorem arcPoint : ArcPoint := by
  intro hp hsplit hce _hSig had has hks hf hi
  exact ArcPointGate839.Root.arcPoint_from_reconstruction
    (ArcPointGate839.Reconstruct.reconstruction hsplit hce) hp hsplit had has hks hf hi

end ArcPointGate839.ArcPoint
