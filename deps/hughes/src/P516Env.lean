import RootDecompDefs479

/-!
unit: envelope lemmas for the frozen `RootDecomp479.Param` (node n76).
`mass_le`: `massExpl` is at most `exp` of an exact exponent built from free bounds on its bases.
`slab_le`: `slabErr` is at most its first summand's bound plus `z` times a polynomial in
`|ν|`, a bound `Tb` on `Z2` and a bound `nb` on `NB`, given `1/M ≤ z`, `1/(AB) ≤ z`, `z ≤ 1`.
-/

namespace P516

open RootDecomp479

lemma pow_le_exp {x c : ℝ} (n : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp c) :
    x ^ n ≤ Real.exp (n * c) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx0 hx n

lemma le_exp_log_add_one {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.log (x + 1)) := by
  rw [Real.exp_log (show (0 : ℝ) < x + 1 by linarith)]
  linarith

theorem mass_le (K0 J R : ℕ) (v0 P T ηm ψm lam h e1 t2 kp : ℝ)
    (hv0 : 0 < v0) (hηm : 0 ≤ ηm) (hψm : 0 ≤ ψm) (hT : 0 ≤ T) (hP : 0 ≤ P)
    (hlam : v0⁻¹ ≤ Real.exp lam) (hh : 2 * ηm ^ 2 * ψm ≤ Real.exp h)
    (he1 : (J : ℝ) + 1 ≤ Real.exp e1)
    (ht2 : 2 * T + 1 ≤ Real.exp t2)
    (hkp : (K0 : ℝ) * P ≤ Real.exp kp) :
    massExpl K0 J R v0 P T ηm ψm ≤
      Real.exp ((K0 : ℝ) * (((J : ℝ) + 1) * (lam + e1)) +
        (2 * (R : ℝ) + 1) * (2 * t2 + ((K0 : ℝ) * ((J : ℝ) + 1)) * kp) +
        (2 * (R : ℝ)) * ((K0 : ℝ) * lam + h)) := by
  have hvi : 0 ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
  have hq0 : 0 ≤ 2 * ηm ^ 2 * ψm := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hψm
  -- factor 1
  have f1a : v0⁻¹ ^ (J + 1) ≤ Real.exp (((J : ℝ) + 1) * lam) := by
    have := pow_le_exp (J + 1) hvi hlam
    push_cast at this
    exact this
  have f1b : (((J + 1).factorial : ℕ) : ℝ) ≤ Real.exp (((J : ℝ) + 1) * e1) := by
    have h1 : (((J + 1).factorial : ℕ) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le_pow (J + 1)
    have h2 : (((J + 1) ^ (J + 1) : ℕ) : ℝ) = ((J : ℝ) + 1) ^ (J + 1) := by norm_cast
    have h3 := pow_le_exp (J + 1) (by positivity : (0 : ℝ) ≤ (J : ℝ) + 1) he1
    push_cast at h3
    calc (((J + 1).factorial : ℕ) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := h1
      _ = ((J : ℝ) + 1) ^ (J + 1) := h2
      _ ≤ Real.exp (((J : ℝ) + 1) * e1) := h3
  have f1 : (v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ)) ^ K0 ≤
      Real.exp ((K0 : ℝ) * (((J : ℝ) + 1) * (lam + e1))) := by
    have hb : v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ) ≤
        Real.exp (((J : ℝ) + 1) * (lam + e1)) := by
      calc v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ)
          ≤ Real.exp (((J : ℝ) + 1) * lam) * Real.exp (((J : ℝ) + 1) * e1) :=
            mul_le_mul f1a f1b (by positivity) (Real.exp_pos _).le
        _ = Real.exp (((J : ℝ) + 1) * (lam + e1)) := by rw [← Real.exp_add]; ring_nf
    exact pow_le_exp K0 (mul_nonneg (pow_nonneg hvi _) (Nat.cast_nonneg _)) hb
  -- factor 2
  have f2 : ((2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1))) ^ (2 * R + 1) ≤
      Real.exp ((2 * (R : ℝ) + 1) * (2 * t2 + ((K0 : ℝ) * ((J : ℝ) + 1)) * kp)) := by
    have g1 : (2 * T + 1) ^ 2 ≤ Real.exp (2 * t2) := by
      have := pow_le_exp 2 (by linarith : (0 : ℝ) ≤ 2 * T + 1) ht2
      push_cast at this
      exact this
    have g2 : ((K0 : ℝ) * P) ^ (K0 * (J + 1)) ≤ Real.exp (((K0 : ℝ) * ((J : ℝ) + 1)) * kp) := by
      have := pow_le_exp (K0 * (J + 1)) (mul_nonneg (Nat.cast_nonneg _) hP) hkp
      push_cast at this
      exact this
    have hb : (2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1)) ≤
        Real.exp (2 * t2 + ((K0 : ℝ) * ((J : ℝ) + 1)) * kp) := by
      rw [Real.exp_add]
      exact mul_le_mul g1 g2 (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) _) (Real.exp_pos _).le
    have := pow_le_exp (2 * R + 1)
      (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) _)) hb
    push_cast at this
    exact this
  -- factor 3
  have f3 : (v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm)) ^ (2 * R) ≤
      Real.exp ((2 * (R : ℝ)) * ((K0 : ℝ) * lam + h)) := by
    have g1 : v0⁻¹ ^ K0 ≤ Real.exp ((K0 : ℝ) * lam) := pow_le_exp K0 hvi hlam
    have hb : v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm) ≤ Real.exp ((K0 : ℝ) * lam + h) := by
      rw [Real.exp_add]
      exact mul_le_mul g1 hh hq0 (Real.exp_pos _).le
    have := pow_le_exp (2 * R) (mul_nonneg (pow_nonneg hvi _) hq0) hb
    push_cast at this
    exact this
  unfold massExpl
  rw [Real.exp_add, Real.exp_add]
  have hf2 : 0 ≤ ((2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1))) ^ (2 * R + 1) :=
    pow_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) _)) _
  have hf3 : 0 ≤ (v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm)) ^ (2 * R) :=
    pow_nonneg (mul_nonneg (pow_nonneg hvi _) hq0) _
  calc (v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ)) ^ K0 *
        ((2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1))) ^ (2 * R + 1) *
        (v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm)) ^ (2 * R)
      ≤ Real.exp ((K0 : ℝ) * (((J : ℝ) + 1) * (lam + e1))) *
          Real.exp ((2 * (R : ℝ) + 1) * (2 * t2 + ((K0 : ℝ) * ((J : ℝ) + 1)) * kp)) *
          Real.exp ((2 * (R : ℝ)) * ((K0 : ℝ) * lam + h)) := by
        apply mul_le_mul (mul_le_mul f1 f2 hf2 (Real.exp_pos _).le) f3 hf3 (by positivity)

theorem slab_le (C0 A B Smax Z2 : ℝ) (M NB : ℕ) (ν : ℤ) (z s1 Tb nb : ℝ)
    (hZ2 : 0 ≤ Z2) (hZT : Z2 ≤ Tb) (hAB : 0 < A * B)
    (hM : 0 < (M : ℝ)) (hMz : ((M : ℝ))⁻¹ ≤ z) (hABz : (A * B)⁻¹ ≤ z) (hz1 : z ≤ 1)
    (hs1 : 2 * M * C0 * Smax ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) ≤ s1)
    (hnb : (NB : ℝ) ≤ nb) :
    slabErr C0 A B Smax Z2 M NB ν ≤
      s1 + z * (48064 * |(ν : ℝ)| * Tb + 34603008 * |(ν : ℝ)| ^ 2 * Tb ^ 2 + 15 * nb) := by
  unfold slabErr
  set n := |(ν : ℝ)| with hn
  have hn0 : 0 ≤ n := abs_nonneg _
  have hu0 : 0 ≤ ((M : ℝ))⁻¹ := inv_nonneg.mpr hM.le
  have hw0 : 0 ≤ (A * B)⁻¹ := inv_nonneg.mpr hAB.le
  have hz0 : 0 ≤ z := le_trans hu0 hMz
  have hTb : 0 ≤ Tb := le_trans hZ2 hZT
  have hx : n * Z2 ≤ n * Tb := mul_le_mul_of_nonneg_left hZT hn0
  have hx0 : 0 ≤ n * Z2 := mul_nonneg hn0 hZ2
  have k1 : 4096 * n * Z2 / M ≤ 4096 * (n * Tb) * z := by
    rw [div_eq_mul_inv]
    have := mul_le_mul hx hMz hu0 (mul_nonneg hn0 hTb)
    nlinarith
  have k1' : 0 ≤ 4096 * n * Z2 / M := by positivity
  have k2 : 512 * n * Z2 / M + 16 * n * Z2 / (A * B) ≤ 528 * (n * Tb) * z := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have a1 := mul_le_mul hx hMz hu0 (mul_nonneg hn0 hTb)
    have a2 := mul_le_mul hx hABz hw0 (mul_nonneg hn0 hTb)
    nlinarith
  have k2' : 0 ≤ 512 * n * Z2 / M + 16 * n * Z2 / (A * B) := by positivity
  have k3 : 15 * (NB : ℝ) / M ≤ 15 * nb * z := by
    rw [div_eq_mul_inv]
    have hnb0 : 0 ≤ nb := le_trans (Nat.cast_nonneg _) hnb
    have := mul_le_mul hnb hMz hu0 hnb0
    nlinarith
  have k4 : 16 * (4096 * n * Z2 / M) * (512 * n * Z2 / M + 16 * n * Z2 / (A * B)) ≤
      34603008 * n ^ 2 * Tb ^ 2 * z := by
    have p1 := mul_le_mul k1 k2 k2' (by positivity)
    have hz2 : z * z ≤ z := by nlinarith
    have hq : 0 ≤ n ^ 2 * Tb ^ 2 := by positivity
    have : 4096 * (n * Tb) * z * (528 * (n * Tb) * z) = 2162688 * (n ^ 2 * Tb ^ 2) * (z * z) := by
      ring
    have p2 : 2162688 * (n ^ 2 * Tb ^ 2) * (z * z) ≤ 2162688 * (n ^ 2 * Tb ^ 2) * z :=
      mul_le_mul_of_nonneg_left hz2 (by positivity)
    nlinarith
  nlinarith [k1, k2, k3, k4, hs1]

end P516
