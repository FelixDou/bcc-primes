import CleanC3
import CleanPieces

/-!
# Verification review: the frozen root `Clean.C3` (n30) from its seven frozen pieces.

Written independently of the executor's `Composition.lean`. The theorem assumes exactly the
frozen statements of n19, n20, n21, n22, n25, n28, n29, in that order, and nothing else.
-/

namespace RV334

open Reg Matrix

/-- The final comparison of constants: `a δ + b e ≤ (a + b)(δ + e)` for nonnegative reals. -/
theorem scalar_le (a b δ e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    a * δ + b * e ≤ (a + b) * (δ + e) := by
  nlinarith [mul_nonneg ha he, mul_nonneg hb hδ]

theorem c3_of_pieces (h0 : Clean.BoundOps) (h1 : Clean.Compress) (h2 : Clean.SharedDecomp)
    (h3 : Clean.EnlErr) (h4 : Clean.CmpBound) (h5 : Clean.BlockRed) (h6 : Clean.E0Bound) :
    Clean.C3 := by
  intro hT1 hB1 hNB X k L A0 f v0 ηm ψm T0 G0 G1 g hcmp hBand hv0 hV hf hw hη hψ hY hL hA0
    hηs hψs hrep B
  -- Signs, all from the root's premises.
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hG0 : 0 ≤ G0 :=
    le_trans (MeasureTheory.integral_nonneg (fun v => norm_nonneg (g v))) hrep.2.2.1
  have hG1 : 0 ≤ G1 := by
    have h := hrep.2.2.2 1 one_pos
    rw [div_one] at h
    exact le_trans (MeasureTheory.integral_nonneg (fun v => norm_nonneg (g v))) h
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < k.Y := by linarith
  have hfpos : 0 < f := by linarith
  have hlog : 0 < Real.log (2 * k.Y) := Real.log_pos (by linarith)
  have hLA : 0 < L ^ (-A0) := Real.rpow_pos_of_pos hLpos _
  have hYA : 0 < k.Y ^ (-(0.1 : ℝ)) := Real.rpow_pos_of_pos hYpos _
  have hq : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hLpos.le _
  have hδ0 : 0 ≤ L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) := by
    have := mul_pos hLA hlog
    have := mul_pos hYA hlog
    linarith
  have he0 : 0 ≤ (1 + L ^ (3 * A0)) * f⁻¹ :=
    mul_nonneg (by linarith) (inv_nonneg.mpr hfpos.le)
  have hCb : 0 ≤ Clean.Cb T0 := by
    unfold Clean.Cb Box.boxConstant
    positivity
  have hCone : 0 ≤ Clean.Cone (Clean.Cb T0) G0 G1 := by
    unfold Clean.Cone
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hpre : 0 ≤ 3 * ηm ^ 2 * (v0⁻¹) ^ X.K :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ηm)) (pow_nonneg (inv_nonneg.mpr hv0.le) _)
  have ha0 : 0 ≤ 3 * ηm ^ 2 * (v0⁻¹) ^ X.K * Clean.Cone (Clean.Cb T0) G0 G1 :=
    mul_nonneg hpre hCone
  have hb0 : 0 ≤ Clean.Cschur X.K v0 ηm ψm T0 := by
    unfold Clean.Cschur
    have h1' : (0 : ℝ) ≤ (X.K : ℝ) := Nat.cast_nonneg _
    have h2' : (0 : ℝ) ≤ 2 * |T0| + 1 := by positivity
    have h3' : (0 : ℝ) ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
    have h4' : (0 : ℝ) ≤ ηm ^ 2 := sq_nonneg ηm
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1') h2') h4')
      hψm) h3'
  -- The common bound for every `E0` that `BlockRed` asks for, from `E0Bound` at `Cbox = Cb T0`.
  have hM0 : 0 ≤ Clean.Cone (Clean.Cb T0) G0 G1 *
      (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) :=
    mul_nonneg hCone hδ0
  have hE0 : ∀ (A A' : ℝ) (ε : ℤ) (W : Finset ℤ), 1 ≤ A → 1 ≤ A' →
      A * A' ≤ Clean.Cb T0 * k.Y → A ≤ Clean.Cb T0 * k.Y ^ (0.8 : ℝ) →
      A' ≤ Clean.Cb T0 * k.Y ^ (0.8 : ℝ) → (ε = 1 ∨ ε = -1) →
      IsBound (Clean.E0 k A A' ε W) (Clean.Cone (Clean.Cb T0) G0 G1 *
        (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))) := by
    intro A A' ε W hA hA' hAA hA8 hA'8 hε
    exact h6 hNB k L A0 G0 G1 (Clean.Cb T0) A A' g ε W hcmp hL hA0 hY hrep hA hA' hAA hA8 hA'8 hε
  -- The comparison-coefficient premise of `EnlErr`, from `CmpBound` and `k.cmp = cmpM1`.
  have hcmpB : ∀ n : ℤ, ‖k.cmp n‖ ≤ 4 * L ^ (3 * A0) / k.Y := by
    intro n
    rw [hcmp]
    exact h4 L A0 k.Y n hL hA0 hY
  -- `JoinedSupport` for the paper's matrix, from the definition of `AAAof`.
  have hJS : JoinedSupport (Dirty.setup X)
      (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) := by
    intro s t hst
    by_contra hj
    apply hst
    simp [Dirty.AAAof, hj]
  -- The constant of the root and its nonnegativity.
  have hQ0 : 0 ≤ Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
      (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
        (1 + L ^ (3 * A0)) * f⁻¹) := by
    unfold Clean.Cclean
    exact mul_nonneg (add_nonneg ha0 hb0) (add_nonneg hδ0 he0)
  -- At every shared `H`: `TH = Tenl - (Tenl - TH)`, `BlockRed` + `EnlErr` + `BoundOps`.
  have hTH : ∀ H : Finset (Dirty.setup X).S, Clean.IsShared (Dirty.setup X) H →
      IsBound (Clean.TH (Dirty.setup X)
          (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) H)
        (Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹)) := by
    intro H hH
    have hT := h5 hB1 X k v0 ηm T0 _ H hBand hv0 hV hη hηs hψs hY hM0 hH hE0
    have hE := h3 hT1 X k L A0 f v0 ηm ψm T0 H hBand hv0 hV hf hw hη hψ hY hψs hcmpB hH
    have hsub := h0.1 _ _ _ _ _ _ hT hE
    rw [sub_sub_cancel] at hsub
    refine h0.2 _ _ _ _ _ hsub ?_
    have key := scalar_le (3 * ηm ^ 2 * (v0⁻¹) ^ X.K * Clean.Cone (Clean.Cb T0) G0 G1)
      (Clean.Cschur X.K v0 ηm ψm T0)
      (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))
      ((1 + L ^ (3 * A0)) * f⁻¹) ha0 hb0 hδ0 he0
    unfold Clean.Cclean
    calc 3 * ηm ^ 2 * (v0⁻¹) ^ X.K * (Clean.Cone (Clean.Cb T0) G0 G1 *
            (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))) +
          Clean.Cschur X.K v0 ηm ψm T0 * (1 + L ^ (3 * A0)) * f⁻¹
        = 3 * ηm ^ 2 * (v0⁻¹) ^ X.K * Clean.Cone (Clean.Cb T0) G0 G1 *
            (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) +
          Clean.Cschur X.K v0 ηm ψm T0 * ((1 + L ^ (3 * A0)) * f⁻¹) := by ring
      _ ≤ _ := key
  -- `SharedDecomp` then `Compress`.
  have hN := h2 (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k))
    _ hQ0 hJS hTH
  exact h1 (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) B _ hN

end RV334
