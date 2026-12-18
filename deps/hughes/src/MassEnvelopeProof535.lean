import MassSum535
import RootEdgeScaleFacts487
namespace MassEnvelopeProof535
open Reg Count Dirty Engine EngineRoot RootEdge487 RootDecomp479 Finset
open MassCounts535 MassKernel535 MassSum535
open Classical

lemma exponent_cap (F : Fixed) (X : Data) (L : ℝ)
    (hL : 1 ≤ L) (hκ : 0 ≤ F.κ)
    (hJ : (X.J:ℝ) ≤ L^F.κ) (hH0 : 0 ≤ H X F.c)
    (hH : H X F.c ≤ alpha * L^F.θ) :
    ((X.J:ℝ)+2)*H X F.c ≤ 3*alpha*L^u F := by
  have hLK : 1 ≤ L^F.κ := Real.one_le_rpow hL hκ
  have hpow : L^F.κ * L^F.θ = L^u F := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    congr 1
    unfold u
    ring
  calc ((X.J:ℝ)+2)*H X F.c ≤ (3*L^F.κ)*(alpha*L^F.θ) :=
      mul_le_mul (by linarith) hH hH0 (by positivity)
    _ = 3*alpha*L^u F := by rw [← hpow]; ring

lemma scalar_absorb (F : Fixed) (T t E : ℝ) (hT : 1 ≤ T) (ht : 1 ≤ t)
    (hlog : Real.log T ≤ CT F * t) (hE : E ≤ 3*alpha*t) :
    9 * T^2 * W F * Real.exp E ≤ Real.exp (CM F * t) := by
  have hW : 1 ≤ W F := le_max_left _ _
  have hWp : 0 < W F := by linarith
  have hTp : 0 < T := by linarith
  have hlogW : 0 ≤ Real.log (W F) := Real.log_nonneg hW
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  calc 9 * T^2 * W F * Real.exp E =
      Real.exp (2*Real.log 3 + 2*Real.log T + Real.log (W F) + E) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, show 2 * Real.log 3 = Real.log 3 + Real.log 3 by ring,
          show 2 * Real.log T = Real.log T + Real.log T by ring, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<3),
          Real.exp_log hTp, Real.exp_log hWp]
        ring
    _ ≤ Real.exp (CM F * t) := by
      apply Real.exp_le_exp.mpr
      have hh : 2*Real.log 3 + Real.log (W F) ≤ (2*Real.log 3 + Real.log (W F))*t :=
        le_mul_of_one_le_right (by positivity) ht
      unfold CM
      nlinarith

theorem massEnvelope (hScale : RootEdge487.ScaleFacts) : RootEdge487.MassEnvelope := by
  intro F hF
  obtain ⟨x0,hx02,hs⟩ := hScale F hF
  refine ⟨x0,hx02,?_⟩
  intro x hx X hX k A B hat ha comp rev
  obtain ⟨hL1,hm,hH0,hH,hr,hactive⟩ := hs x hx X hX k A B hat
  obtain ⟨hd,hdup,hT,hlogT⟩ := hactive ha
  have hη : ∀ t, |k.η t| ≤ F.ηm := hat.1.2.2.2.2.1
  have hψ : ∀ t, |k.ψ1 t| ≤ F.ψm := by
    intro t
    rw [hat.1.2.2.2.2.2.2]
    exact hF.2.2.2.2.2.2.2.2.2.1 t
  have hcmp : ∀ n, ‖k.cmp n‖ ≤ 1 := by
    intro n
    rw [hat.1.2.2.2.1]
    exact cmp_bound _ _ _ _
  have hJ : (X.J:ℝ) ≤ (Real.log x)^F.κ := hat.1.1.2.2.2.1
  have hκ : 0 ≤ F.κ := hF.2.2.1.le
  have ht : 1 ≤ (Real.log x)^u F := Real.one_le_rpow hL1 (by unfold u; linarith [hF.2.2.2.1])
  have hE := exponent_cap F X (Real.log x) hL1 hκ hJ hH0 hH
  have hW : 0 ≤ W F := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  calc C (setup X)^2 * ∑ p ∈ keys X F.ν (size F k), weight X k comp rev p
      ≤ ((boxT (size F k)).card:ℝ) * W F * Real.exp (((X.J:ℝ)+2)*H X F.c) :=
        sum_keys F X k (size F k) F.c comp rev hη hψ hcmp hr
    _ ≤ 9*(size F k)^2 * W F * Real.exp (((X.J:ℝ)+2)*H X F.c) := by
      gcongr
      exact box_card _ hT
    _ ≤ Real.exp (CM F * (Real.log x)^u F) := scalar_absorb F _ _ _ hT ht hlogT hE

end MassEnvelopeProof535
