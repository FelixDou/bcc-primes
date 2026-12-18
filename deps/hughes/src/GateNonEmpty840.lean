import MajFoldPlan

/-!
unit. Proof of the frozen statement `ArcsFold.ArcsMJ.ArcsNonEmpty` of MajFoldPlan.lean
(sha256 3e2b9a03577751cf...; graph node n37; the paper lines 889, 1041).

Route: with `c = 2 L^A0 / Y > 0` and `ε = min (1/2) (c/|ν|)`, the interval `[0, ε]` lies in `M1nu`
(witness `kk = 1`, `h = 0`; `dZ (fract (-νθ)) ≤ |-νθ| = |ν| θ ≤ c` by `round_le` at `-⌊-νθ⌋`), and
`M1nu ⊆ [0,1)` has finite measure.
-/

namespace ArcsFold.Gate840N

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory

/-- `[0, ε] ⊆ M1nu L A0 Y ν` for `ε = min (1/2) ((2 L^A0 / Y) / |ν|)`. -/
theorem Icc_in_M1nu840 (L A0 Y : ℝ) (ν : ℤ) (hLA : 1 ≤ L ^ A0) (hY : 0 < Y) :
    Set.Icc (0 : ℝ) (min (1 / 2) ((2 * L ^ A0 / Y) / |(ν : ℝ)|)) ⊆ M1nu L A0 Y ν := by
  intro θ hθ
  obtain ⟨h0, h1⟩ := hθ
  have hθ12 : θ ≤ 1 / 2 := h1.trans (min_le_left _ _)
  have hθc : θ ≤ (2 * L ^ A0 / Y) / |(ν : ℝ)| := h1.trans (min_le_right _ _)
  have hcpos : 0 ≤ 2 * L ^ A0 / Y := by positivity
  refine ⟨h0, by linarith, Int.fract_nonneg _, Int.fract_lt_one _, 1, 0, le_refl 1,
    by exact_mod_cast hLA, by simp, ?_⟩
  -- `dZ (fract (-νθ) - 0/1) ≤ 2 L^A0 / Y`
  unfold ArcsFold.Dirty.dZ
  refine (round_le _ (-⌊-(ν : ℝ) * θ⌋)).trans ?_
  rw [← Int.self_sub_floor]
  have e : -(ν : ℝ) * θ - ⌊-(ν : ℝ) * θ⌋ - ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) -
      ((-⌊-(ν : ℝ) * θ⌋ : ℤ) : ℝ) = -(ν : ℝ) * θ := by push_cast; ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg h0]
  rcases eq_or_ne ν 0 with hν | hν
  · subst hν; simpa using hcpos
  · have hνpos : 0 < |(ν : ℝ)| := abs_pos.mpr (by exact_mod_cast hν)
    calc |(ν : ℝ)| * θ ≤ |(ν : ℝ)| * ((2 * L ^ A0 / Y) / |(ν : ℝ)|) :=
          mul_le_mul_of_nonneg_left hθc (abs_nonneg _)
      _ = 2 * L ^ A0 / Y := by field_simp

theorem arcsNonEmpty_holds : ArcsFold.ArcsMJ.ArcsNonEmpty := by
  intro L A0 Y ν hL hA0 hY hν
  have hLA : (1 : ℝ) ≤ L ^ A0 := Real.one_le_rpow hL hA0
  have hνpos : (0 : ℝ) < |(ν : ℝ)| := abs_pos.mpr (by exact_mod_cast hν)
  have hεpos : 0 < min (1 / 2 : ℝ) ((2 * L ^ A0 / Y) / |(ν : ℝ)|) :=
    lt_min (by norm_num) (by positivity)
  have hsub := Icc_in_M1nu840 L A0 Y ν hLA hY
  have hfin : volume (M1nu L A0 Y ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Set.Ico (0 : ℝ) 1)) ?_ (measure_mono ?_)
    · simp [Real.volume_Ico]
    · intro θ hθ; exact ⟨hθ.1, hθ.2.1⟩
  have hpos : volume (M1nu L A0 Y ν) ≠ 0 := by
    intro h0
    have hle := measure_mono (μ := volume) hsub
    rw [Real.volume_Icc, h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos hfin

end ArcsFold.Gate840N
