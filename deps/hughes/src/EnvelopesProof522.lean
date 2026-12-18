import RootEdgeEnvelopes487
import RootEdgeStartFacts487
import RootEdgeGeometryEnvelopes487
import RootEdgeMassEnvelope487

/-! unit: n119 `RootEdge487.Envelopes` from n115 `StartFacts`, n116 `GeometryEnvelopes`
and n117 `MassEnvelope`. Envelopes is the conjunction of the three conclusions, so the
threshold is the maximum of the three thresholds, chosen after `F` and before `x`. -/

namespace EnvelopesProof522
open RootEdge487

theorem envelopes (h1 : RootEdge487.StartFacts) (h2 : RootEdge487.GeometryEnvelopes)
    (h3 : RootEdge487.MassEnvelope) : RootEdge487.Envelopes := by
  intro F hF
  obtain ⟨x1, hx1, H1⟩ := h1 F hF
  obtain ⟨x2, _hx2, H2⟩ := h2 F hF
  obtain ⟨x3, _hx3, H3⟩ := h3 F hF
  refine ⟨max x1 (max x2 x3), le_trans hx1 (le_max_left _ _), ?_⟩
  intro x hx X hX k A B hAt hact
  have e1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have e2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have e3 : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H1 x e1 X hX k A B hAt hact
  obtain ⟨b1, b2⟩ := H2 x e2 X hX k A B hAt hact
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2,
    fun comp rev => H3 x e3 X hX k A B hAt hact comp rev⟩

end EnvelopesProof522
