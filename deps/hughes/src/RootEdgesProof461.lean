import RootEdges461

namespace EngineRoot
open Reg Count Dirty Engine MeasureTheory

 theorem analyticEdges461 : AnalyticEdgePins461 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact integral_undef hf
  · norm_num
  · norm_num
  · intro x hx
    exact ⟨Real.rpow_def_of_neg hx _, Real.rpow_def_of_neg hx _⟩
  · rw [Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0)]
    simp
  · rw [Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0)]
    simp
  · intro x
    rw [← Real.log_abs x]
    exact Real.log_nonpos_iff (abs_nonneg x)
  · exact Real.log_zero
  · exact Real.log_one
  · simp
  · intro x a hx
    exact Real.rpow_def_of_nonpos hx a
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog : 0 < Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hx
      have h1 : (1 : ℝ) ≤ Real.log x := by simpa using h
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h1
    exact ⟨hxpos, hlog, Real.rpow_pos_of_pos hxpos _, Real.rpow_pos_of_pos hxpos _⟩
  · intro K0 hK0 X hX
    constructor
    · exact (Real.exp_mul _ _).symm
    · exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  · omega
  · intro n hn
    omega

 theorem emptyScale461 : EmptyScalePin461 := by
  intro X k hk G hG Dd hD hwindow
  have hnat : (0 : ℝ) ≤ Dd := Nat.cast_nonneg Dd
  linarith [hwindow.2]

 theorem rootHypExact461 : RootHypExact := by
  unfold RootHypExact
  intros
  rfl
end EngineRoot
