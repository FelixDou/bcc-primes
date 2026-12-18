import FoldKerInvUniform800806
import ArcsFoldPlan
namespace FoldKerGate806
/-- The approved assembly implication; the constructed proof actually needs no mixed-bound input. -/
theorem assembly : ArcsFold.ArcsMJ.KerInvAssembly := by
  intro _
  exact FoldKer800806.kerInv
end FoldKerGate806
