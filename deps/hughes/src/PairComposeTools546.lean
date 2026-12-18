import Mathlib

/-! Scalar bookkeeping for the paper lines 1023–1024. No stage assumptions. -/
namespace PairCompose546

lemma complementary_powers (z t : ℝ) (hz : 0 ≤ z) :
    z ^ (1 - t) * z ^ t = z := by
  calc
    _ = z ^ ((1 - t) + t) := (Real.rpow_add' hz (by ring_nf; norm_num)).symm
    _ = z := by simp

lemma scalar_bound (D N M V cn c0 U Z L E r : ℝ)
    (hD : 0 ≤ D) (hN0 : 0 ≤ N) (hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hcn : 1 ≤ cn) (hc0 : 1 ≤ c0) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hL : 0 ≤ L) (hr : 1 / 2 ≤ r)
    (hN : N ≤ cn * U * Z)
    (hM : M ≤ U * c0 * L ^ (-(2 * r * E))) (hV : V ≤ Real.exp (2 * r)) :
    D * N ^ (1 - 1 / (2 * r)) * M ^ (1 / (2 * r)) * (V * Z) ^ (1 / (2 * r)) ≤
      (D * cn * c0 * Real.exp 1) * U * Z * L ^ (-E) := by
  have hr0 : 0 < r := by linarith
  have hden : 2 * r ≠ 0 := by positivity
  have ht : 0 < 1 / (2 * r) := by positivity
  have ht1 : 1 / (2 * r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hp : 0 ≤ 1 - 1 / (2 * r) := by linarith
  have hcn0 : 0 ≤ cn := by linarith
  have hc00 : 0 ≤ c0 := by linarith
  have he : Real.exp (2 * r) ^ (1 / (2 * r)) = Real.exp 1 := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hpow : (L ^ (-(2 * r * E))) ^ (1 / (2 * r)) = L ^ (-E) := by
    rw [← Real.rpow_mul hL]
    congr 1
    field_simp
  calc
    _ ≤ D * (cn * U * Z) ^ (1 - 1 / (2 * r)) *
        (U * c0 * L ^ (-(2 * r * E))) ^ (1 / (2 * r)) *
        (Real.exp (2 * r) * Z) ^ (1 / (2 * r)) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0 hN hp) hD
        · exact Real.rpow_le_rpow hM0 hM ht.le
        · positivity
        · positivity
      · exact Real.rpow_le_rpow (mul_nonneg hV0 hZ) (mul_le_mul_of_nonneg_right hV hZ) ht.le
      · positivity
      · positivity
    _ = (D * cn ^ (1 - 1 / (2 * r)) * c0 ^ (1 / (2 * r)) * Real.exp 1) *
        U * Z * L ^ (-E) := by
      rw [Real.mul_rpow (mul_nonneg hcn0 hU) hZ, Real.mul_rpow hcn0 hU,
        Real.mul_rpow (mul_nonneg hU hc00) (Real.rpow_nonneg hL _),
        Real.mul_rpow hU hc00, Real.mul_rpow (Real.exp_pos _).le hZ, he, hpow]
      calc
        _ = (D * cn ^ (1 - 1 / (2 * r)) * c0 ^ (1 / (2 * r)) * Real.exp 1) *
            (U ^ (1 - 1 / (2 * r)) * U ^ (1 / (2 * r))) *
            (Z ^ (1 - 1 / (2 * r)) * Z ^ (1 / (2 * r))) * L ^ (-E) := by ring
        _ = _ := by rw [complementary_powers U _ hU, complementary_powers Z _ hZ]
    _ ≤ _ := by
      gcongr
      · exact Real.rpow_le_self_of_one_le hcn (by linarith)
      · exact Real.rpow_le_self_of_one_le hc0 ht1

end PairCompose546
