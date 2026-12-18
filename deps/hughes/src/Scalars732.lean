import MsPlan
namespace PrimProbe732
lemma quarter_root (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1/4:ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

lemma log_power_bound (A x : ℝ) (hA : 0 < A) (hx : 1 ≤ x) :
    Real.log x ^ (3*A) ≤ (12*A)^(3*A) * x^(1/4:ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have h12 : 0 < 12*A := by positivity
  have hh := Real.log_le_rpow_div hx0 (inv_pos.mpr h12)
  rw [div_inv_eq_mul] at hh
  calc
    Real.log x ^ (3*A) ≤ (x^((12*A)⁻¹) * (12*A))^(3*A) :=
      Real.rpow_le_rpow (Real.log_nonneg hx) hh (by positivity)
    _ = (12*A)^(3*A) * x^(1/4:ℝ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx0 _) h12.le, ← Real.rpow_mul hx0]
      have hexp : (12*A)⁻¹ * (3*A) = (1/4:ℝ) := by field_simp; ring
      rw [hexp, mul_comm]

lemma log_scale (L B : ℝ) (hL : 0 < L) :
    (L/2)^(-B) = (2:ℝ)^B * L^(-B) := by
  rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]

lemma log_qpow (A L : ℝ) (hL : 0 < L) (q k : ℕ) (hq : (q:ℝ) ≤ L^A) :
    (q:ℝ)^k ≤ L^((k:ℝ)*A) := by
  calc
    (q:ℝ)^k ≤ (L^A)^k := by gcongr
    _ = L^((k:ℝ)*A) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; ring

lemma small_scalar (A K x : ℝ) (q : ℕ) (hA : 0 < A) (hK : 0 ≤ K)
    (hx : 2 ≤ x) (hq : (q:ℝ) ≤ Real.log x ^ A) :
    K * (q:ℝ) * x * (Real.log x/2)^(-(4*A)) * (q:ℝ)^2 ≤
      (K * (2:ℝ)^(4*A)) * x * Real.log x ^ (-A) := by
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  rw [log_scale _ _ hL]
  calc
    K * (q:ℝ) * x * ((2:ℝ)^(4*A) * Real.log x^(-(4*A))) * (q:ℝ)^2 =
        K * (2:ℝ)^(4*A) * x * ((q:ℝ)^3 * Real.log x^(-(4*A))) := by ring
    _ ≤ K * (2:ℝ)^(4*A) * x * (Real.log x^(3*A) * Real.log x^(-(4*A))) := by
      have hp := log_qpow A (Real.log x) hL q 3 hq
      norm_num only [Nat.cast_ofNat] at hp
      gcongr
    _ = (K * (2:ℝ)^(4*A)) * x * Real.log x^(-A) := by
      rw [← Real.rpow_add hL]
      ring_nf

lemma tail_scalar (A x : ℝ) (q : ℕ) (hA : 0 < A)
    (hx : 2 ≤ x) (hq : (q:ℝ) ≤ Real.log x ^ A) :
    x * (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 ≤
      (12*A)^(3*A) * x * Real.log x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hroot : 0 < x^(1/4:ℝ) := Real.rpow_pos_of_pos hx0 _
  have hp := log_qpow A (Real.log x) hL q 2 hq
  norm_num only [Nat.cast_ofNat] at hp
  have hh := log_power_bound A x hA (by linarith)
  have hid : Real.log x^(2*A) = Real.log x^(3*A) * Real.log x^(-A) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  rw [quarter_root x hx0.le]
  calc
    x * (x^(1/4:ℝ))⁻¹ * (q:ℝ)^2 ≤ x * (x^(1/4:ℝ))⁻¹ * Real.log x^(2*A) := by gcongr
    _ = x * (x^(1/4:ℝ))⁻¹ * (Real.log x^(3*A) * Real.log x^(-A)) := by rw [hid]
    _ ≤ x * (x^(1/4:ℝ))⁻¹ * (((12*A)^(3*A) * x^(1/4:ℝ)) * Real.log x^(-A)) := by
      gcongr
    _ = (12*A)^(3*A) * x * Real.log x^(-A) := by field_simp

lemma small_endpoint (A x : ℝ) (hA : 0 < A) (hx : 2 ≤ x) (hx4 : x ≤ 4) :
    1 ≤ Real.log 4 ^ A * Real.log x ^ (-A) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : Real.log x ^ A ≤ Real.log 4 ^ A :=
    Real.rpow_le_rpow hL.le (Real.log_le_log (by linarith) hx4) hA.le
  rw [Real.rpow_neg hL.le]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hL A)).mpr (by simpa using hp)

end PrimProbe732
