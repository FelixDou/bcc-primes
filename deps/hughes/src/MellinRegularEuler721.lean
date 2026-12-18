import MellinEuler721

namespace MellinWork721
open Finset

theorem tsum_negative_rpow_le (beta : ℝ) (hbeta : 0 < beta) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - beta)) ≤ 1 + 1 / beta := by
  let s : ℝ := -1 - beta
  have hs : s < -1 := by dsimp [s]; linarith
  have hanti : AntitoneOn (fun r : ℝ => r ^ s) (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by linarith)
  have ht := AntitoneOn.tsum_comp_add_le_integral (f := fun r : ℝ => r ^ s) 1
    (by simpa only [Nat.cast_one] using hanti)
    (by simpa only [Nat.cast_one] using
      integrableOn_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ) < 1))
    (by intro t ht; apply Real.rpow_nonneg; have := Set.mem_Ioi.mp ht; norm_num at this; linarith)
  simp only [Nat.cast_one] at ht
  rw [integral_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ) < 1)] at ht
  have hval : -(1 : ℝ) ^ (s + 1) / (s + 1) = 1 / beta := by
    rw [Real.one_rpow]
    have heq : s + 1 = -beta := by dsimp [s]; ring
    rw [heq]
    simp
  rw [hval] at ht
  have hfull := Real.summable_nat_rpow.mpr hs
  have hsplit := hfull.sum_add_tsum_nat_add 2
  calc
    _ = 1 + ∑' n : ℕ, (n + 2 : ℝ) ^ s := by
      rw [← hsplit]
      norm_num [sum_range_succ, Real.zero_rpow (by linarith : s ≠ 0), Nat.cast_add]
    _ ≤ 1 + 1 / beta := add_le_add le_rfl (by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using ht)

theorem regular_euler_product_le (Y beta : ℝ) (hbeta : 0 < beta) :
    (∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (p : ℝ) ^ (-1 - beta))⁻¹) ≤ 1 + 1 / beta := by
  classical
  let s : ℝ := -1 - beta
  have hs : s < -1 := by dsimp [s]; linarith
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by intro m n; rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  let P := Nat.primesLE ⌊Y⌋₊
  have hgeo : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ s‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hgeo P).2
  have hPfilter : P.filter Nat.Prime = P := filter_eq_self.mpr
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  rw [hPfilter] at H
  have Hnat : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s))
      (∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹) := hasSum_subtype_iff_indicator.mp H
  have hcomp : ∀ n : ℕ, (Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s) n ≤ (n : ℝ) ^ s := by
    intro n
    by_cases hn : n ∈ Nat.factoredNumbers P
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) s
  calc
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ s :=
      hasSum_le hcomp Hnat (Real.summable_nat_rpow.mpr hs).hasSum
    _ ≤ 1 + 1 / beta := tsum_negative_rpow_le beta hbeta

end MellinWork721
