import ThmCofPlan

/-!
Proof of the frozen `ThmCofPlan.UnitGamma` (node n48), fresh namespace.
For `S ≠ 0`: `‖conj S / ‖S‖‖ = ‖S‖ / ‖S‖ = 1` and `conj S / ‖S‖ * S = ‖S‖^2 / ‖S‖ = ‖S‖`; for `S = 0` both sides are `0`.
-/

namespace Fab61UnitGamma

open Dirty EngineEnd Finset

theorem unitGamma : ThmCofPlan.UnitGamma := by
  intro X ξ G ν x h
  by_cases hS : ThmCof.Sh X ξ G ν x h = 0
  · simp [hS]
  · simp only [hS, ite_false]
    have hn : (‖ThmCof.Sh X ξ G ν x h‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hS
    have hn' : ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    constructor
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]
    · have hc : (starRingEnd ℂ) (ThmCof.Sh X ξ G ν x h) * ThmCof.Sh X ξ G ν x h =
          ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [div_mul_eq_mul_div, hc, pow_two, mul_div_assoc, div_self hn', mul_one]

end Fab61UnitGamma
