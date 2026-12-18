import EngineBParts

namespace EngineBParts

open MeasureTheory Engine Dirty

/-- Composition only; the five hypotheses are exactly the recorded input Props. -/
theorem root_of (hPins : BZeroPins) (h1 : Test1Bound) (hCount : ProductCount)
    (h2 : Test2Markov) (hA : Arithmetic) : Engine.B := by
  refine ⟨hPins, ?_⟩
  intro K0 hK0 c κ Cflat cY hc hκ hflat hcY
  obtain ⟨Cbad, L0, _, hL0, hfinal⟩ := hA.2 K0 hK0 κ Cflat cY hκ hflat hcY
  refine ⟨Cbad, L0, ?_⟩
  intro L hL X hX k G hG hHyp
  obtain ⟨hw0, hw, hcard⟩ :=
    hCount.2.2 K0 hK0 c κ Cflat cY L hc hκ hflat hcY
      (hL0.trans hL) X hX k G hG hHyp
  let w0 : ℝ := Real.log (BFirst K0 hK0 X hX)
  have hexp : Real.exp w0 = BFirst K0 hK0 X hX :=
    Real.exp_log (Real.exp_pos _)
  have hfirst : Cflat * Real.log L ≤ w0 := by
    simpa only [w0, BFirst, Real.log_exp] using
      hHyp.2.2.1 (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))
  have hbad1 := h1 X k G hG hHyp.2.2.2.2.1
  have hY : 0 ≤ k.Y := le_trans (by norm_num) hHyp.2.2.2.2.1
  have hbad2 := h2 X G (200 * Real.exp (-(7 / 20 : ℝ) * w0))
    (by positivity) (fun I hI =>
      hA.1 w0 (X.w (I.max' hI))
        ((products X G I (I.max' hI)).card : ℝ)
        (Nat.cast_nonneg _) (hw _) (hcard I hI))
  have hscalar := hfinal L hL X.J w0 k.Y hfirst hHyp.2.2.2.1
    hHyp.2.2.2.2.1 (by simpa only [hexp] using hHyp.2.2.2.2.2)
  have hcover : {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)} ⊆
      {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} ∪
        {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} := by
    intro r hr
    by_cases hgood1 : Test1r X k G r
    · exact Or.inr ⟨hr.1, hr.2.1, fun hgood2 => hr.2.2 ⟨hgood1, hgood2⟩⟩
    · exact Or.inl ⟨hr.1, hr.2.1, hgood1⟩
  calc
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)}
        ≤ volume ({r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} ∪
            {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r}) := measure_mono hcover
    _ ≤ volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} +
          volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (-(1 / 2 : ℝ))) +
          ENNReal.ofReal ((2 : ℝ) ^ X.K *
            (200 * Real.exp (-(7 / 20 : ℝ) * w0))) := add_le_add hbad1 hbad2
    _ = ENNReal.ofReal (2 * ((X.J + 1 : ℕ) : ℝ) ^ K0 * k.Y ^ (-(1 / 2 : ℝ)) +
          200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0)) := by
      rw [hX, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (Cbad * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ))) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [hexp] using hscalar

end EngineBParts
