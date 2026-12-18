import ZsRoute

/-!
# The root of the route of `Z` (n8, the paper lines 1090-1098), for the gate

`root : Small → ZetaRight → LargeU → Assembly → ArcsZS.Z`, hypotheses in the order of
`pg lean n8 --uses n13 --uses n14 --uses n46 --uses n47`. The proof is the `ArcsZSRouteRoot.root`
(RouteRoot.lean, sha256 ab00678acaab2063..., evidence on n46), unchanged except for the module and namespace
(fresh).
-/

namespace ZsRoot695

open ArcsZS ArcsZSPlan ArcsZSRoute Complex

theorem root (hS : Small) (hZR : ZetaRight) (hL : LargeU) (hA : Assembly) : ArcsZS.Z := by
  intro hF δ C0 hδ hC0
  obtain ⟨C, x0, hb⟩ := hL hF hZR δ C0 hδ hC0
  have hη : 0 < eta δ C0 := by unfold ArcsZSRoute.eta; positivity
  obtain ⟨C', x0', hz⟩ := hA hS δ C0 (eta δ C0 / 8) C x0 hδ hC0 (by positivity) hb
  exact ⟨eta δ C0 / 8, C', x0', by positivity, hz⟩

end ZsRoot695
