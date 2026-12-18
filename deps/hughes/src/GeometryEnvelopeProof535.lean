import GeometryProduct535
import GeometryBoundary535
namespace GeometryEnvelopeProof535
open Reg Count Dirty Engine EngineRoot RootEdge487 RootDecomp479
open GeometryProduct535 GeometryLog535 GeometryBoundary535

 theorem geometryEnvelopes (hScale : RootEdge487.ScaleFacts) : RootEdge487.GeometryEnvelopes := by
  intro F hF
  obtain ⟨x0,hx02,hs⟩ := hScale F hF
  refine ⟨x0,hx02,?_⟩
  intro x hx X hX k A B hat ha
  obtain ⟨hL,hm,hH0,hH,hr,hactive⟩ := hs x hx X hX k A B hat
  obtain ⟨hd,hdup,hT,hlogT⟩ := hactive ha
  have hκ : 0 < F.κ := hF.2.2.1
  have hθ : 0 < F.θ := hF.2.2.2.1
  have hcθ : 0 ≤ F.cθ := hF.2.2.2.2.2.2.2.2.1.le
  have hJ : (X.J:ℝ) ≤ (Real.log x)^F.κ := hat.1.1.2.2.2.1
  have hY : 1 ≤ k.Y := hat.1.1.2.2.2.2.1
  have hlogY : Real.log k.Y ≤ F.cθ*(Real.log x)^F.θ := hat.1.2.2.1
  have ht : 1 ≤ (Real.log x)^u F := Real.one_le_rpow hL (by unfold u; linarith)
  constructor
  · intro p hp
    calc (RootEdge487.modulus X p:ℝ) ≤ Real.exp (((X.J:ℝ)+2)*H X F.c) := modulus_cap F x X hX k A B (size F k) hat p hp
      _ ≤ Real.exp (3*alpha*(Real.log x)^u F) := by
        apply Real.exp_le_exp.mpr
        have hh := power_H F X.J 2 (Real.log x) (H X F.c) hL hκ.le hJ hH0 hH
        norm_num at hh
        exact hh
  · exact boundary_bound F X k (Real.log x) (size F k) ht hT hlogT
      (root_bound F X k (Real.log x) hX hL hκ hθ hcθ hJ hm hH0 hH hY hlogY)

end GeometryEnvelopeProof535
