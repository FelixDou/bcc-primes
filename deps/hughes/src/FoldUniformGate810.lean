import ArcsFoldUniform810Defs

-- Prospective gate package: the supplemental statement must first be filed and audited.
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.ArcsAL ArcsFold.ArcsMJ Complex MeasureTheory
namespace FoldUniformGate810

/-- Ready for --uses [ArcIntFit]; ArcIntBody remains in UniformFit's visible body. -/
theorem uniformFit_of (hfit : ArcsFold.ArcsMJ.ArcIntFit) : ArcsFold.ArcsMJ.UniformFit := by
  intro hbody ψ0 hψ hc K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη hηs hc2 hκ0 hκ1 hθ0 hθ1
    hBq hBd hC hA hcY hcX hv0
  obtain ⟨j, Cflat0, hb⟩ := hbody K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη hηs hc2 hκ0 hκ1 hθ0 hθ1
    hBq hBd hC hA hcY hcX hv0
  obtain ⟨CF, x0f, hCF, hf⟩ := hfit ψ0 hψ hc Bd hBd j
  refine ⟨j, Cflat0, CF, hCF, fun Cflat hCflat => ?_⟩
  obtain ⟨K, x0b, hK⟩ := hb Cflat hCflat
  refine ⟨K, max x0f x0b, ?_⟩
  intro x hx X hX k M N μ1 μ2 lam q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 hB hw hv hq1 hq hs1
    hs1q hs2 hs2q hM hN hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1s hβ1 hβ2s hβ2 hlam
  obtain ⟨_, _, F, hFc, hFd, hFi, hinv⟩ := hf x M N lam (le_of_max_le_left hx) hM hN hlam
  refine ⟨F, hFc, hFd, hFi, hinv, ?_⟩
  exact hK x (le_of_max_le_right hx) X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2
    F hB hw hv hq1 hq hs1 hs1q hs2 hs2q hM hN hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1s hβ1 hβ2s hβ2 hFc hFd


end FoldUniformGate810
