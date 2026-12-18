import ThmCofPlan

/-!
# `ThmCof.MainStd` from `ThmCofPlan.StdStart` (node n47 `--uses n55`)

For each display, take `K0` and `C_♭0` from the matching Low body, apply its conclusion at `C_♭ = C_♭0` and the
start `w1 = (log x)^κ`, which is admissible (`C_♭0 log log x ≤ (log x)^κ`) for `x ≥ x1` by `StdStart`;
the threshold becomes `max x0 x1`.
-/

namespace Op1163MainStd

open Dirty EngineEnd Finset

theorem mainStd_of (hS : ThmCofPlan.StdStart) : ThmCof.MainStd := by
  intro h1 h2
  constructor
  · intro c κ θ A hc hθ hθ2 hκ hκθ hκ3 hA
    obtain ⟨K0, hK0, Cflat0, hCf⟩ := h1 c κ θ A hc hθ hθ2 hκ hκθ hκ3 hA
    refine ⟨K0, hK0, fun ν hν => ?_⟩
    obtain ⟨C, x0, hx⟩ := hCf Cflat0 le_rfl ν hν
    obtain ⟨x1, hx1⟩ := hS κ Cflat0 hκ
    refine ⟨C, max x0 x1, fun x hx0 X hXK ξ g hSB hξ hg hgp => ?_⟩
    exact hx x (le_of_max_le_left hx0) (Real.log x ^ κ) X hXK ξ g
      (hx1 x (le_of_max_le_right hx0)) le_rfl hSB hξ hg hgp
  · intro A hA
    obtain ⟨B, hB⟩ := h2 A hA
    refine ⟨B, fun c κ θ hc hθ hθ2 hκ hκθ hκ3 => ?_⟩
    obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ hc hθ hθ2 hκ hκθ hκ3
    refine ⟨K0, hK0, fun ν hν => ?_⟩
    obtain ⟨C, x0, hx⟩ := hCf Cflat0 le_rfl ν hν
    obtain ⟨x1, hx1⟩ := hS κ Cflat0 hκ
    refine ⟨C, max x0 x1, fun x hx0 X hXK ξ w hSB hξ hwB hwZ => ?_⟩
    exact hx x (le_of_max_le_left hx0) (Real.log x ^ κ) X hXK ξ w
      (hx1 x (le_of_max_le_right hx0)) le_rfl hSB hξ hwB hwZ

end Op1163MainStd
