import ThmCofPlan

/-!
`ThmCof.Main2` (node n41) from the frozen `ThmCofPlan.Regroup` (n45) and
`ThmCofPlan.UnitGamma` (n48), fresh namespace. As for `Main1`, with `Cof2.Cof2Body` (`fa = 1`,
the same `B`) and `G = Λ - Λ_w` cast to `ℂ`, exactly as in `ThmCof.Body2`.
-/

namespace Fab61Main2

open Dirty EngineEnd Finset

theorem main2_of (hR : ThmCofPlan.Regroup) (hU : ThmCofPlan.UnitGamma) : ThmCof.Main2 := by
  intro hC A hA
  obtain ⟨B, hB⟩ := hC A hA
  refine ⟨B, fun c κ θ hc hκ hθ hcκθ => ?_⟩
  obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ 1 hc hκ hθ hcκθ le_rfl
  refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨C, x0, hx⟩ := hCf Cflat hCflat ν hν
  refine ⟨C, max x0 (|(ν : ℝ)| + 1), fun x hx0 X hXK ξ w hB1 hB2 hB3 hB4 hξ hwB hwZ => ?_⟩
  have hγ1 := fun h => (hU X (sig ξ)
    (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h).1
  have hγ2 := fun h => (hU X (sig ξ)
    (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h).2
  have key := hx x (le_of_max_le_left hx0) X hXK ξ _ w hB1 hB2 hB3 hB4 hξ hγ1 hwB hwZ
  rw [hR X (sig ξ) _ _ ν x (le_of_max_le_right hx0), Finset.sum_congr rfl (fun h _ => hγ2 h),
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun h _ => norm_nonneg _))] at key
  exact key

end Fab61Main2
