import Cof2Pins

/-! Kernel proof of the frozen pin `Cof2Pins.LwNonneg` (node n48): `0 ≤ Cof2.Lw w n` for every real `w` and
natural `n`. Every factor `p / (p - 1)` of `cZ w` has `p ≥ 2`, so it is at least `1`, and `cZ w ≥ 1`; `RZ w n`
is `0` or `1`. -/

namespace PinPfNonneg

open Finset

theorem one_le_cZ (w : ℝ) : 1 ≤ Rough.cZ w := by
  unfold Rough.cZ
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem RZ_cases (w : ℝ) (n : ℕ) : ArcsMS.RZ w n = 0 ∨ ArcsMS.RZ w n = 1 := by
  unfold ArcsMS.RZ
  split_ifs <;> simp

theorem nonneg : Cof2Pins.LwNonneg := by
  intro w n
  unfold Cof2.Lw
  have h1 := one_le_cZ w
  rcases RZ_cases w n with h | h <;> rw [h] <;> linarith

end PinPfNonneg
