import TypeIAssemblyDefs972
noncomputable section
namespace CofClassMainNorm984

theorem bound (S : ℂ) (D E L Z A Cs Cd Cp : ℝ) (hL : 1 ≤ L) (hZ : 0 < Z)
    (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd) (hCp : 0 ≤ Cp)
    (hS : ‖S‖ ≤ Cs*(1+L)^2) (hD : |D| ≤ Cd*L^(-A))
    (hE : |E| ≤ Cp*(1+L)^2/Z) :
    ‖S*((D^2+E : ℝ) : ℂ)‖ ≤ (4*Cs*Cd^2+16*Cs*Cp)*(L^(2-2*A)+L^(4 : ℝ)/Z) := by
  have hLp : 0 < L := by linarith
  have hpoly : (1+L)^2 ≤ 4*L^2 := by nlinarith
  have hS4 : ‖S‖ ≤ 4*Cs*L^2 := by
    exact hS.trans (by nlinarith [mul_le_mul_of_nonneg_left hpoly hCs])
  have hDsq : D^2 ≤ Cd^2*(L^(-A))^2 := by
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg D) hD 2
  have hE4 : |E| ≤ 4*Cp*L^2/Z := hE.trans
    (div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hpoly hCp]) hZ.le)
  have hreal : ‖((D^2+E : ℝ) : ℂ)‖ ≤ Cd^2*(L^(-A))^2+4*Cp*L^2/Z := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (show |D^2+E| ≤ |D^2|+|E| from by simpa only [Real.norm_eq_abs] using norm_add_le (D^2) E).trans (add_le_add (by simpa only [abs_of_nonneg (sq_nonneg D)] using hDsq) hE4)
  have hsq : (L^(-A))^2 = L^((-A)*2) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hLp.le]
    norm_num
  have heq1 : L^2*(L^(-A))^2 = L^(2-2*A) := by
    rw [hsq,← Real.rpow_natCast,← Real.rpow_add hLp]
    congr 1; ring
  have heq2 : L^2*L^2 = L^(4 : ℝ) := by
    norm_num only [Real.rpow_ofNat]
    ring
  calc
    _ ≤ (4*Cs*L^2)*(Cd^2*(L^(-A))^2+4*Cp*L^2/Z) := by
      rw [norm_mul]
      exact mul_le_mul hS4 hreal (norm_nonneg _) (by positivity)
    _ = (4*Cs*Cd^2)*(L^2*(L^(-A))^2)+(16*Cs*Cp)*(L^2*L^2/Z) := by ring
    _ = (4*Cs*Cd^2)*L^(2-2*A)+(16*Cs*Cp)*(L^(4 : ℝ)/Z) := by rw [heq1,heq2]
    _ ≤ _ := by
      have hcross1 : 0 ≤ (4*Cs*Cd^2)*(L^(4 : ℝ)/Z) := by positivity
      have hcross2 : 0 ≤ (16*Cs*Cp)*L^(2-2*A) := by positivity
      nlinarith

end CofClassMainNorm984
