import ParamsScalars699

namespace Params699
open ArcsZSRoute

lemma quotient_bound (N f D K p d r : ℝ) (hN : 1 ≤ N) (hf0 : 0 ≤ f)
    (hK : 0 ≤ K) (hf : f ≤ K * N ^ p) (hD : N ^ d ≤ D) (hexp : p - d ≤ r) :
    f / D ≤ K * N ^ r := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  calc
    f / D ≤ f / N ^ d := div_le_div_of_nonneg_left hf0 (by positivity) hD
    _ ≤ K * N ^ p / N ^ d := div_le_div_of_nonneg_right hf (by positivity)
    _ = K * N ^ (p - d) := by rw [mul_div_assoc, power_div N p d hN0]
    _ ≤ K * N ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hK

noncomputable def truncConst (e : ℝ) : ℝ :=
  32 * (1 + 1 / (e / 4)) * (2 : ℝ) ^ (1 + e / 4)
noncomputable def leftConst (e A : ℝ) : ℝ :=
  16 * Real.pi * zconst e A * (2 : ℝ) ^ (1 - e)
noncomputable def horizConst (e A : ℝ) : ℝ :=
  32 * (5 * e / 4) * zconst e A * (2 : ℝ) ^ (1 + e / 4)
noncomputable def errConst (e A : ℝ) : ℝ :=
  3 + truncConst e + 1 / (2 * Real.pi) * (leftConst e A + horizConst e A)

lemma err_bound (e A N u y : ℝ) (he : 0 < e) (he400 : e ≤ 1 / 400)
    (hA : 0 ≤ A) (hN : 1 ≤ N) (hu : 0 < u) (huN : u ≤ N ^ A)
    (hy : 1 ≤ y) (hyN : y ≤ 2 * N)
    (hq : (4.45 * e ^ (3 / 2 : ℝ)) * A ≤ e / 4) :
    err e N u y ≤ errConst e A * N ^ (1 - e / 8) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hy0 : 0 ≤ y := le_trans zero_le_one hy
  have hh : 0 < hp e N := Real.rpow_pos_of_pos hN0 _
  have hT : 0 < Tp e N := Real.rpow_pos_of_pos hN0 _
  have hz0 : 0 ≤ zbd e u := by
    unfold zbd
    have : 0 ≤ Real.log (2 * u + 2) := Real.log_nonneg (by linarith)
    positivity
  have hK0 : 0 ≤ zconst e A := zconst_nonneg e A he hA
  have hz : zbd e u ≤ zconst e A * N ^ (3 * e / 8) :=
    zbd_bound e A N u he hA hN hu huN hq
  have hya : y ^ (1 + e / 4) ≤ 2 ^ (1 + e / 4) * N ^ (1 + e / 4) :=
    ypow_bound N y (1 + e / 4) hN0 hy0 hyN (by linarith)
  have hys : y ^ (1 - e) ≤ 2 ^ (1 - e) * N ^ (1 - e) :=
    ypow_bound N y (1 - e) hN0 hy0 hyN (by linarith)
  have htarget : 1 ≤ N ^ (1 - e / 8) := Real.one_le_rpow hN (by linarith)
  have hsm : hp e N * y + 1 ≤ 3 * N ^ (1 - e / 8) := by
    have hmul : hp e N * y ≤ 2 * N ^ (1 - e / 4) := by
      calc
        hp e N * y ≤ hp e N * (2 * N) := mul_le_mul_of_nonneg_left hyN hh.le
        _ = 2 * N ^ (1 - e / 4) := by
          unfold hp
          rw [show 1 - e / 4 = -(e / 4) + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
          ring
    have hpow : N ^ (1 - e / 4) ≤ N ^ (1 - e / 8) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    linarith
  have hht : hp e N * Tp e N = N ^ (3 * e / 4) := by
    unfold hp Tp
    rw [power_prod N _ _ hN0]
    congr 1
    ring
  have htr : 32 * (1 + 1 / ((1 + e / 4) - 1)) * y ^ (1 + e / 4) /
      (hp e N * Tp e N) ≤ truncConst e * N ^ (1 - e / 8) := by
    have hc : 0 ≤ 32 * (1 + 1 / (e / 4)) := by positivity
    have hf : 32 * (1 + 1 / (e / 4)) * y ^ (1 + e / 4) ≤
        truncConst e * N ^ (1 + e / 4) := by
      unfold truncConst
      calc
        _ ≤ 32 * (1 + 1 / (e / 4)) * (2 ^ (1 + e / 4) * N ^ (1 + e / 4)) :=
          mul_le_mul_of_nonneg_left hya hc
        _ = _ := by ring
    have hb := quotient_bound N (32 * (1 + 1 / (e / 4)) * y ^ (1 + e / 4))
      (hp e N * Tp e N) (truncConst e) (1 + e / 4) (3 * e / 4) (1 - e / 8)
      hN (by positivity) (by unfold truncConst; positivity) hf (le_of_eq hht.symm) (by linarith)
    simpa only [add_sub_cancel_left] using hb
  have hl : 16 * Real.pi * zbd e u * y ^ (1 - e) / hp e N ≤
      leftConst e A * N ^ (1 - e / 8) := by
    have hf : 16 * Real.pi * zbd e u * y ^ (1 - e) ≤
        leftConst e A * N ^ (3 * e / 8 + (1 - e)) := by
      calc
        _ ≤ 16 * Real.pi * (zconst e A * N ^ (3 * e / 8)) *
            (2 ^ (1 - e) * N ^ (1 - e)) := by gcongr
        _ = _ := by
          unfold leftConst
          rw [Real.rpow_add hN0]
          ring
    exact quotient_bound N _ _ (leftConst e A) _ (-(e / 4)) _ hN
      (by positivity) (by unfold leftConst; positivity) hf (by rfl) (by linarith)
  have hT2 : Tp e N ^ 2 = N ^ (2 * e) := by
    unfold Tp
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  have hden : N ^ (7 * e / 4) ≤ hp e N * (1 + Tp e N ^ 2) := by
    calc
      N ^ (7 * e / 4) = hp e N * Tp e N ^ 2 := by
        rw [hT2]
        unfold hp
        rw [power_prod N _ _ hN0]
        congr 1
        ring
      _ ≤ hp e N * (1 + Tp e N ^ 2) := by gcongr; linarith
  have hhor : 32 * ((1 + e / 4) - (1 - e)) * zbd e u * y ^ (1 + e / 4) /
      (hp e N * (1 + Tp e N ^ 2)) ≤ horizConst e A * N ^ (1 - e / 8) := by
    have hdif : (1 + e / 4) - (1 - e) = 5 * e / 4 := by ring
    rw [hdif]
    have hf : 32 * (5 * e / 4) * zbd e u * y ^ (1 + e / 4) ≤
        horizConst e A * N ^ (3 * e / 8 + (1 + e / 4)) := by
      calc
        _ ≤ 32 * (5 * e / 4) * (zconst e A * N ^ (3 * e / 8)) *
            (2 ^ (1 + e / 4) * N ^ (1 + e / 4)) := by gcongr
        _ = _ := by
          unfold horizConst
          rw [Real.rpow_add hN0 (3 * e / 8) (1 + e / 4)]
          ring
    exact quotient_bound N _ _ (horizConst e A) _ (7 * e / 4) _ hN
      (by positivity) (by unfold horizConst; positivity) hf hden (by linarith)
  unfold err errConst
  calc
    _ ≤ 3 * N ^ (1 - e / 8) + truncConst e * N ^ (1 - e / 8) +
        1 / (2 * Real.pi) * (leftConst e A * N ^ (1 - e / 8) +
          horizConst e A * N ^ (1 - e / 8)) := by gcongr
    _ = _ := by ring

end Params699
