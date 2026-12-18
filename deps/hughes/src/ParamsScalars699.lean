import ZsRoute

namespace Params699
open ArcsZSRoute

lemma eta_data (δ C0 : ℝ) (hδ : 0 < δ) (hC : 0 < C0) :
    0 < eta δ C0 ∧ eta δ C0 ≤ 1 / 400 ∧
      (4.45 * (eta δ C0) ^ (3 / 2 : ℝ)) * (C0 / δ) ≤ eta δ C0 / 4 := by
  let A := C0 / δ
  have hA : 0 < A := div_pos hC hδ
  have hd : 0 < 400 * (A + 1) ^ 2 := by positivity
  have he : 0 < eta δ C0 := by unfold eta; exact one_div_pos.mpr hd
  have he400 : eta δ C0 ≤ 1 / 400 := by
    change 1 / (400 * (A + 1) ^ 2) ≤ 1 / 400
    apply (div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 400)).2
    nlinarith [sq_nonneg A]
  have hs : Real.sqrt (eta δ C0) = 1 / (20 * (A + 1)) := by
    have hr : 0 ≤ 1 / (20 * (A + 1)) := by positivity
    have hid : eta δ C0 = (1 / (20 * (A + 1))) ^ 2 := by
      change 1 / (400 * (A + 1) ^ 2) = (1 / (20 * (A + 1))) ^ 2
      field_simp
      <;> ring
    rw [hid, Real.sqrt_sq hr]
  have hthree : (eta δ C0) ^ (3 / 2 : ℝ) = eta δ C0 * Real.sqrt (eta δ C0) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add he,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  refine ⟨he, he400, ?_⟩
  have hratio : (4.45 : ℝ) * A / (20 * (A + 1)) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 20 * (A + 1))).2
    linarith
  calc
    (4.45 * (eta δ C0) ^ (3 / 2 : ℝ)) * (C0 / δ) =
        eta δ C0 * ((4.45 : ℝ) * A / (20 * (A + 1))) := by rw [hthree, hs]; ring
    _ ≤ eta δ C0 * (1 / 4) := mul_le_mul_of_nonneg_left hratio he.le
    _ = eta δ C0 / 4 := by ring

noncomputable def zconst (e A : ℝ) : ℝ :=
  82 * (2 : ℝ) ^ (4.45 * e ^ (3 / 2 : ℝ)) * (Real.log 4 + A / (e / 8))

lemma zconst_nonneg (e A : ℝ) (he : 0 < e) (hA : 0 ≤ A) : 0 ≤ zconst e A := by
  unfold zconst
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

lemma zbd_bound (e A N u : ℝ) (he : 0 < e) (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hu : 0 < u) (huN : u ≤ N ^ A)
    (hq : (4.45 * e ^ (3 / 2 : ℝ)) * A ≤ e / 4) :
    zbd e u ≤ zconst e A * N ^ (3 * e / 8) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let q : ℝ := 4.45 * e ^ (3 / 2 : ℝ)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hNA : 1 ≤ N ^ A := Real.one_le_rpow hN hA
  have hNb : 1 ≤ N ^ (e / 8) := Real.one_le_rpow hN (by positivity)
  have hp : (2 * u) ^ q ≤ 2 ^ q * N ^ (e / 4) := by
    calc
      (2 * u) ^ q ≤ (2 * N ^ A) ^ q :=
        Real.rpow_le_rpow (by positivity) (by linarith) hq0
      _ = 2 ^ q * N ^ (A * q) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
          ← Real.rpow_mul hN0.le]
      _ ≤ 2 ^ q * N ^ (e / 4) := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN ?_) (by positivity)
        dsimp [q]; nlinarith [hq]
  have hl : Real.log (2 * u + 2) ≤
      (Real.log 4 + A / (e / 8)) * N ^ (e / 8) := by
    calc
      Real.log (2 * u + 2) ≤ Real.log (4 * N ^ A) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 4 + A * Real.log N := by
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity), Real.log_rpow hN0]
      _ ≤ Real.log 4 * N ^ (e / 8) + A * (N ^ (e / 8) / (e / 8)) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hNb
        · exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hN0.le (by positivity)) hA
      _ = (Real.log 4 + A / (e / 8)) * N ^ (e / 8) := by ring
  have hlog0 : 0 ≤ Real.log (2 * u + 2) := Real.log_nonneg (by linarith)
  unfold zbd zconst
  change 82 * (2 * u) ^ q * Real.log (2 * u + 2) ≤
    82 * 2 ^ q * (Real.log 4 + A / (e / 8)) * N ^ (3 * e / 8)
  calc
    82 * (2 * u) ^ q * Real.log (2 * u + 2) ≤
        82 * (2 ^ q * N ^ (e / 4)) *
          ((Real.log 4 + A / (e / 8)) * N ^ (e / 8)) := by gcongr
    _ = 82 * 2 ^ q * (Real.log 4 + A / (e / 8)) * N ^ (3 * e / 8) := by
      rw [show 3 * e / 8 = e / 4 + e / 8 by ring, Real.rpow_add hN0]
      ring

lemma ypow_bound (N y p : ℝ) (hN : 0 < N) (hy : 0 ≤ y) (hyN : y ≤ 2 * N)
    (hp : 0 ≤ p) : y ^ p ≤ 2 ^ p * N ^ p := by
  calc
    y ^ p ≤ (2 * N) ^ p := Real.rpow_le_rpow hy hyN hp
    _ = 2 ^ p * N ^ p := Real.mul_rpow (by norm_num) hN.le

lemma power_prod (N a b : ℝ) (hN : 0 < N) : N ^ a * N ^ b = N ^ (a + b) :=
  (Real.rpow_add hN a b).symm

lemma power_div (N a b : ℝ) (hN : 0 < N) : N ^ a / N ^ b = N ^ (a - b) :=
  (Real.rpow_sub hN a b).symm

end Params699
