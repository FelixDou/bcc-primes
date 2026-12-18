import EngAsmPlan
import EngLive853

/-!
# unit: `EngLive853.engLive` proves the plan candidate's `EngineAsm.Plan.EngLive`
(EngAsmPlan.lean of unit checkpoint n35, sha256 1df57d7e7a7551729a5e85b0611b5220ed988fa5f7708a46989155babe293031).
The candidate has the same twelve data conjuncts, a different binder order, and no band-nonempty conjunct.
-/

namespace EngLivePlan853

theorem engLive_plan : EngineAsm.Plan.EngLive := by
  intro K0 c κ θ C cX Cflat hK0 hc hκ hθ hθκ hC hcX hCf
  obtain ⟨x1, hx1⟩ := EngLive853.engLive K0 hK0 c κ θ C cX Cflat hc hκ hθ hθκ hC hcX hCf
  refine ⟨x1, fun x hx => ?_⟩
  obtain ⟨X, hXK, M, N, γ, ξ, α, β, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hα, hβ, -⟩ :=
    hx1 x hx
  exact ⟨X, hXK, M, N, γ, ξ, α, β, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hα, hβ⟩

end EngLivePlan853
