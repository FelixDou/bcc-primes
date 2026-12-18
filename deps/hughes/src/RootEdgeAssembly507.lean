import RootEdgeBadSplit487
import RootEdgeEmptyEdges487
import RootEdgeModelBound487
import RootEdgeEnvelopes487
import RootEdgeEdgeComparison487

namespace RootEdgeAssembly507
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

theorem target (hSplit : BadSplit) (hEmpty : EmptyEdges) (hModel : ModelBound)
    (hEnvelope : Envelopes) (hCompare : EdgeComparison) : EngineRoot.E := by
  classical
  intro ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψm T0 ψ
    hν hc hκ hθ hκθ hA0 hflat hcY hcθ hψ hψsupport
  let F : Fixed := ⟨ν, K0, hK0, c, κ, θ, A0, Cflat, cY, cθ, ηm, ψm, T0, ψ⟩
  have hF : Valid F :=
    ⟨hν, hc, hκ, hθ, hκθ, hA0, hflat, hcY, hcθ, hψ, hψsupport⟩
  obtain ⟨Cbad, xm, hCbad, hxm, hModelAt⟩ := hModel F hF
  obtain ⟨xe, hxe, hEnvelopeAt⟩ := hEnvelope F hF
  obtain ⟨xc, hxc, hCompareAt⟩ := hCompare F hF
  let d : ℝ := 15 * sumConstant F * Cbad / (Real.pi ^ 2 / 6)
  have hζ : 0 < Real.pi ^ 2 / 6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  have hs : 0 ≤ sumConstant F := by
    unfold sumConstant U
    positivity
  have hd : 0 ≤ d := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hs) (by linarith)) hζ.le
  refine ⟨2 * (d + 1), max xm (max xe xc), ?_⟩
  intro x hx X hX k A B hroot hA hB
  have hxm' : xm ≤ x := (le_max_left _ _).trans hx
  have hxe' : xe ≤ x := (le_max_left xe xc).trans ((le_max_right _ _).trans hx)
  have hxc' : xc ≤ x := (le_max_right xe xc).trans ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hxm.trans hxm')
  have hAB : 0 ≤ A * B := mul_nonneg
    ((Real.rpow_nonneg hxpos.le _).trans hA) ((Real.rpow_nonneg hxpos.le _).trans hB)
  have hAt : At F x X hX k A B := ⟨hroot, hA, hB⟩
  let y : ℝ := Real.log x ^ (3 * F.A0) * f F X hX ^ (-(1 / 3 : ℝ))
  let z : ℝ := x ^ (-(1 / 4000 : ℝ))
  have hy : 0 ≤ y := by
    apply mul_nonneg
    · exact Real.rpow_nonneg (Real.log_nonneg (by linarith [hxm.trans hxm'])) _
    · apply Real.rpow_nonneg
      unfold f BFirst
      positivity
  have hz : 0 ≤ z := Real.rpow_nonneg hxpos.le _
  have hRHS : 0 ≤ 2 * (d + 1) * (A * B) * (y + z) := by positivity
  have hmode (comp : Bool) :
      edgeMass X k ν A B (arithK X k (Real.log x) A0 ν A B comp false) ≤
        2 * (d + 1) * (A * B) * (y + z) := by
    by_cases hactive : active X k
    · have hsize : 1 ≤ size F k := (hEnvelopeAt x hxe' X hX k A B hAt hactive).2.2.2.1
      have hone (rev : Bool) :
          oneMass X k (Real.log x) A0 ν A B comp rev ≤ A * B * (d * y + z) := by
        have hm := (hModelAt x hxm' X hX k A B (size F k) hAt hsize comp rev).2
        have he := (abs_le.mp (hCompareAt x hxc' X hX k A B hAt hactive comp rev)).2
        have hscale := mul_le_mul_of_nonneg_left hm (div_nonneg hAB hζ.le)
        have heq : A * B / (Real.pi ^ 2 / 6) *
            (15 * sumConstant F * Cbad * Real.log x ^ (3 * F.A0) *
              f F X hX ^ (-(1 / 3 : ℝ))) = A * B * (d * y) := by
          dsimp [d, y]
          ring
        rw [heq] at hscale
        change oneMass X k (Real.log x) A0 ν A B comp rev -
          A * B / (Real.pi ^ 2 / 6) * modelIntegral X k ν A B (size F k) comp rev ≤
            A * B * z at he
        linarith
      calc
        _ ≤ oneMass X k (Real.log x) A0 ν A B comp false +
            oneMass X k (Real.log x) A0 ν A B comp true :=
          hSplit X k (Real.log x) A0 ν A B comp
        _ ≤ 2 * (A * B * (d * y + z)) := by linarith [hone false, hone true]
        _ ≤ 2 * (d + 1) * (A * B) * (y + z) := by
          nlinarith [mul_nonneg hAB hy, mul_nonneg hAB (mul_nonneg hd hz)]
    · have hno : NoOmissionWindow461 X k := by
        simpa only [active, not_not] using hactive
      have hb := hSplit X k (Real.log x) A0 ν A B comp
      rw [hEmpty X k (Real.log x) A0 ν A B hno comp false,
        hEmpty X k (Real.log x) A0 ν A B hno comp true, add_zero] at hb
      exact hb.trans hRHS
  constructor
  · have hraw := hmode false
    have hk : arithK X k (Real.log x) A0 ν A B false false = kNuRaw X k ν A B := by
      funext s t
      rfl
    rw [hk] at hraw
    simpa only [y, z, f, F] using hraw
  · have hcomp := hmode true
    have hk : arithK X k (Real.log x) A0 ν A B true false =
        kNuComp X k (Real.log x) A0 ν A B := by
      funext s t
      rfl
    rw [hk] at hcomp
    simpa only [y, z, f, F] using hcomp

end RootEdgeAssembly507
