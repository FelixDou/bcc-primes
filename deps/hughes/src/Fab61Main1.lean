import ThmCofPlan

/-!
`ThmCof.Main1` (node n39) from the frozen `ThmCofPlan.Regroup` (n45) and
`ThmCofPlan.UnitGamma` (n48), fresh namespace. Apply `Cof.CofBody` with `fa = 1` and
`γ(h) = conj(S_h)/|S_h|` (`0` when `S_h = 0`), `S_h = ThmCof.Sh X (sig ξ) g ν x h`: by `Regroup`
(for `x ≥ |ν| + 1`) the sum over `n` equals `∑_h γ(h) S_h = ∑_h |S_h|`, a nonnegative real.
The threshold is `max x0 (|ν| + 1)`.
-/

namespace Fab61Main1

open Dirty EngineEnd Finset

theorem main1_of (hR : ThmCofPlan.Regroup) (hU : ThmCofPlan.UnitGamma) : ThmCof.Main1 := by
  intro hC c κ θ A hc hκ hθ hcκθ hA
  obtain ⟨K0, hK0, Cflat0, hCf⟩ := hC c κ θ A 1 hc hκ hθ hcκθ hA le_rfl
  refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨C, x0, hx⟩ := hCf Cflat hCflat ν hν
  refine ⟨C, max x0 (|(ν : ℝ)| + 1), fun x hx0 X hXK ξ g g0 hB1 hB2 hB3 hB4 hξ hg => ?_⟩
  have hγ1 := fun h => (hU X (sig ξ) g ν x h).1
  have hγ2 := fun h => (hU X (sig ξ) g ν x h).2
  have key := hx x (le_of_max_le_left hx0) X hXK ξ _ g g0 hB1 hB2 hB3 hB4 hξ hγ1 hg
  rw [hR X (sig ξ) g _ ν x (le_of_max_le_right hx0), Finset.sum_congr rfl (fun h _ => hγ2 h),
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun h _ => norm_nonneg _))] at key
  exact key

end Fab61Main1
