import M3Bounds
open Filter Topology
namespace M3Proof

theorem part_a : MainM3.M3a := by
  intro G A0 K hG hA0 hK
  let a : ℝ := 4 * (1 / 2 : ℝ) * K + 1
  have hlim := stretched_exp a 1 (by norm_num)
  have hevent : ∀ᶠ L : ℝ in atTop, L ^ a * Real.exp (-1 * L ^ (1 / 10 : ℝ)) < 1 :=
    (tendsto_order.1 hlim).2 1 (by norm_num)
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 hevent
  refine ⟨max L1 4, ?_⟩
  intro L hL f J R hf hJ hR
  subst f J R
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hlarge := (hL1 L ((le_max_left _ _).trans hL)).le
  refine ⟨(ceil_bounds L hL4).1, (ceil_bounds L hL4).2,
    ratio_le_one L hL4 K (by linarith), ?_⟩
  have hexp : 0 < Real.exp (L ^ (1 / 10 : ℝ)) := Real.exp_pos _
  have hid : Real.exp (-1 * L ^ (1 / 10 : ℝ)) =
      (Real.exp (L ^ (1 / 10 : ℝ)))⁻¹ := by rw [neg_one_mul, Real.exp_neg]
  rw [hid, ← div_eq_mul_inv] at hlarge
  exact (div_le_one hexp).mp hlarge
end M3Proof
