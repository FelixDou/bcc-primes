import MsChain

namespace SmallT754

lemma log_power_bound (A c X : ℝ) (hA : 0 < A) (hc : 0 < c) (hX : 1 ≤ X) :
    Real.log X ^ A ≤ (A / c)^A * X^c := by
  have hX0 : 0 ≤ X := by linarith
  have hh := Real.log_le_rpow_div hX0 (div_pos hc hA)
  calc
    Real.log X ^ A ≤ (X^(c/A) / (c/A))^A :=
      Real.rpow_le_rpow (Real.log_nonneg hX) hh hA.le
    _ = (A/c)^A * X^c := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hX0 _) (by positivity),
        ← Real.rpow_mul hX0]
      have he : c/A*A = c := by field_simp
      have hi : (c/A)⁻¹ = A/c := by field_simp
      rw [he, hi, mul_comm]

lemma modulus_transfer (A E c L : ℝ) (hc : 0 < c) (hL : 1 ≤ L)
    (hE : 0 ≤ E) (hlarge : c^(-(A+E+1)) ≤ L) :
    L^A ≤ (c*L)^(A+E+1) := by
  have hL0 : 0 < L := by linarith
  have hp : c^(-(A+E+1)) ≤ L^(E+1) := by
    exact hlarge.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1:ℝ) ≤ E+1 by linarith))
  have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hc.le (A+E+1))
  have hi : c^(A+E+1) * c^(-(A+E+1)) = 1 := by
    rw [← Real.rpow_add hc]; simp
  rw [hi] at hmul
  have hfinal := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hL0.le A)
  calc
    L^A = L^A*1 := by ring
    _ ≤ L^A*(c^(A+E+1)*L^(E+1)) := hfinal
    _ = (c*L)^(A+E+1) := by
      rw [Real.mul_rpow hc.le hL0.le]
      calc
        L^A * (c^(A+E+1)*L^(E+1)) = c^(A+E+1) * (L^A*L^(E+1)) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; congr 2; ring

lemma low_scalar (A c X y : ℝ) (hA : 0 < A) (hc : 0 < c) (hX : 1 < X)
    (hy : X^(2*c)/2 ≤ y) :
    2*X^c ≤ (4*(A/c)^A) * y * Real.log X^(-A) := by
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX
  have hU : 0 < X^c := Real.rpow_pos_of_pos hX0 c
  have hp := log_power_bound A c X hA hc hX.le
  have he : X^(2*c) = X^c * X^c := by rw [← Real.rpow_add hX0]; congr 1; ring
  rw [he] at hy
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*X^c by positivity)
  have hk : 0 ≤ (A/c)^A := by positivity
  have hbig : 2*X^c * Real.log X^A ≤ (4*(A/c)^A)*y := by
    nlinarith [mul_le_mul_of_nonneg_left hy hk]
  have hout := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hL.le (-A))
  have hid : Real.log X^A * Real.log X^(-A) = 1 := by rw [← Real.rpow_add hL]; simp
  simpa only [mul_assoc, hid, mul_one] using hout

lemma high_scalar (A E H L y t : ℝ) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hL : 1 ≤ L) (hy : 0 ≤ y) (ht : |t| ≤ L^E) :
    (1+|t|) * (H * L^(-(A+E+1))) * y ≤ (2*H) * y * L^(-A) := by
  have hL0 : 0 < L := by linarith
  have hone : 1 ≤ L^E := Real.one_le_rpow hL hE
  have htt : 1+|t| ≤ 2*L^E := by linarith
  have hp : L^(-A-1) ≤ L^(-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    (1+|t|) * (H * L^(-(A+E+1))) * y ≤ (2*L^E)*(H*L^(-(A+E+1)))*y := by gcongr
    _ = (2*H)*y*L^(-A-1) := by
      calc
        _ = (2*H)*y*(L^E*L^(-(A+E+1))) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
    _ ≤ _ := by gcongr

end SmallT754
