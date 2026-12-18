import CleanC1
import ClnTensor
import C1Int332

/-!
# C1 proof, core layer

* `Mxi xi A1 A2`: the phase matrix `e(ξ det(k,l))` on `R A1 A2` (same entry expression as `W`).
* `Mxi_shape`: `Mxi (k1,k2) (l1,l2) = Vmat k1 l2 * star (Vmat l1 k2)` (the tensor identity).
* `tail_bound`: every `Mxi` is bounded by `#R ≤ 9 A1 A2 ≤ 9 Cb Y` (Frobenius).
* `four_lt`: `Outside` (at `k = 1`, `h = 0`) forces `4 L^A0 < Y`.
* `core_bound`: if `|ξ - θ| ≤ L^A0/(2Y)`, Dirichlet with `n = ⌊Y/L^A0⌋₊` gives a reduced `c/d`
 with `d ≤ n`, `|ξ - c/d| ≤ 1/(d(n+1))`; `Outside` forces `d > L^A0`; `BoxB3.NormBound` at
 `q = n+1` and the tensor bound give `IsBound Mxi (40 F)`, and `40 F ≤ 160 (Cb+1) Y decay`.
-/

namespace C1P332

open Matrix Reg

/-- The phase matrix `M_ξ(k,l) = e(ξ det(k,l))` on the box. -/
noncomputable def Mxi (xi A1 A2 : ℝ) : Matrix (CleanC1.R A1 A2) (CleanC1.R A1 A2) ℂ :=
  fun k l => BoxB3.e (xi * (CleanC1.det ((k.1 : ℤ), (k.2 : ℤ)) ((l.1 : ℤ), (l.2 : ℤ)) : ℝ))

theorem norm_e (x : ℝ) : ‖BoxB3.e x‖ = 1 := by
  unfold BoxB3.e
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem e_add (a b : ℝ) : BoxB3.e a * BoxB3.e b = BoxB3.e (a + b) := by
  unfold BoxB3.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem Mxi_shape (xi A1 A2 : ℝ) (k l : CleanC1.R A1 A2) :
    Mxi xi A1 A2 k l = BoxB3.Vmat xi A1 A2 k.1 l.2 * star (BoxB3.Vmat xi A1 A2 l.1 k.2) := by
  simp only [Mxi, BoxB3.Vmat, BoxB3.e, CleanC1.det]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem card_symBox_le (A : ℝ) (hA : 1 ≤ A) : ((BoxB3.symBox A).card : ℝ) ≤ 3 * A := by
  unfold BoxB3.symBox
  rw [Int.card_Icc]
  have hf : (0 : ℤ) ≤ ⌊A⌋ := Int.floor_nonneg.mpr (by linarith)
  have h1 : ⌊A⌋ + 1 - -⌊A⌋ = 2 * ⌊A⌋ + 1 := by ring
  rw [h1]
  have h2 : (((2 * ⌊A⌋ + 1 : ℤ)).toNat : ℝ) = ((2 * ⌊A⌋ + 1 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith)]
  rw [h2]
  push_cast
  have := Int.floor_le A
  linarith

theorem card_R_le (A1 A2 : ℝ) (h1 : 1 ≤ A1) (h2 : 1 ≤ A2) :
    (Fintype.card (CleanC1.R A1 A2) : ℝ) ≤ 9 * (A1 * A2) := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  push_cast
  have c1 := card_symBox_le A1 h1
  have c2 := card_symBox_le A2 h2
  have n2 : (0 : ℝ) ≤ ((BoxB3.symBox A2).card : ℝ) := Nat.cast_nonneg _
  calc ((BoxB3.symBox A1).card : ℝ) * ((BoxB3.symBox A2).card : ℝ) ≤ (3 * A1) * (3 * A2) :=
        mul_le_mul c1 c2 n2 (by linarith)
    _ = 9 * (A1 * A2) := by ring

theorem tail_bound {Cb Y A1 A2 : ℝ} (xi : ℝ) (h1 : 1 ≤ A1) (h2 : 1 ≤ A2)
    (h12 : A1 * A2 ≤ Cb * Y) : IsBound (Mxi xi A1 A2) (9 * Cb * Y) := by
  have hF := isBound_entry_le_one (Mxi xi A1 A2) (fun k l => by
    unfold Mxi
    exact (norm_e _).le)
  have hN : Real.sqrt ((Fintype.card (CleanC1.R A1 A2) : ℝ) *
      (Fintype.card (CleanC1.R A1 A2) : ℝ)) = (Fintype.card (CleanC1.R A1 A2) : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg _)
  rw [hN] at hF
  refine Cln.isBound_mono hF ?_
  have := card_R_le A1 A2 h1 h2
  linarith

theorem four_lt {L A0 Y theta : ℝ} (hL : 1 ≤ L) (hA0 : 0 < A0) (hY : 1 ≤ Y)
    (hout : CleanC1.Outside L A0 Y theta) : 4 * L ^ A0 < Y := by
  have ht : 1 ≤ L ^ A0 := Real.one_le_rpow hL hA0.le
  have h := hout 1 le_rfl (by simpa [Real.rpow_eq_pow] using ht) 0 (by simp)
  simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero, Real.rpow_eq_pow] at h
  have hd : BoxB3.dZ theta ≤ 1 / 2 := abs_sub_round theta
  have hYpos : 0 < Y := by linarith
  have h2 : 2 * L ^ A0 / Y < 1 / 2 := lt_of_lt_of_le h hd
  rw [div_lt_iff₀ hYpos] at h2
  linarith

theorem log_ge_one {Y : ℝ} (hY : 4 < Y) : 1 ≤ Real.log (2 * Y) := by
  have he := Real.exp_one_lt_d9
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 * Y) := Real.log_le_log (Real.exp_pos 1) (by linarith)

theorem decay_eq {Y L A0 : ℝ} (hL : 1 ≤ L) :
    CleanC1.decay Y L A0 =
      (L ^ A0)⁻¹ * Real.log (2 * Y) + Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y) := by
  unfold CleanC1.decay
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_neg (by linarith)]

theorem gcd_rat (q : ℚ) : Int.gcd q.num (q.den : ℤ) = 1 := by
  have h := q.reduced
  unfold Nat.Coprime at h
  rw [Int.gcd, Int.natAbs_natCast]
  exact h

theorem core_bound (hNB : BoxB3.NormBound) {Cb Y L A0 A1 A2 theta xi : ℝ}
    (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA0 : 0 < A0) (hA1 : 1 ≤ A1) (hA2 : 1 ≤ A2)
    (hA12 : A1 * A2 ≤ Cb * Y) (hA1c : A1 ≤ Cb * Real.rpow Y (4 / 5 : ℝ))
    (hA2c : A2 ≤ Cb * Real.rpow Y (4 / 5 : ℝ))
    (hout : CleanC1.Outside L A0 Y theta)
    (hxi : |xi - theta| ≤ L ^ A0 / (2 * Y)) :
    IsBound (Mxi xi A1 A2) (160 * (Cb + 1) * (Y * CleanC1.decay Y L A0)) := by
  have hdecay := decay_eq (Y := Y) (A0 := A0) hL
  have hY4 : 4 * L ^ A0 < Y := four_lt hL hA0 hY hout
  have ht1 : 1 ≤ L ^ A0 := Real.one_le_rpow hL hA0.le
  simp only [Real.rpow_eq_pow] at hA1c hA2c
  set t := L ^ A0 with ht_def
  set H := Real.log (2 * Y) with hH_def
  set u := Y ^ (-(1 / 10 : ℝ)) with hu_def
  set w := Y ^ (4 / 5 : ℝ) with hw_def
  have htpos : 0 < t := by linarith
  have hYpos : 0 < Y := by linarith
  have hCb : 0 < Cb := by nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hA2)]
  have hH1 : 1 ≤ H := log_ge_one (by linarith)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hYpos.le _
  have hw0 : 0 ≤ w := Real.rpow_nonneg hYpos.le _
  have hwu : w ≤ Y * u := by
    have h1 : Y * u = Y ^ ((1 : ℝ) + -(1 / 10 : ℝ)) := by
      rw [Real.rpow_add hYpos, Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  -- Dirichlet at n = ⌊Y/t⌋₊
  have hYt : 4 < Y / t := by
    rw [lt_div_iff₀ htpos]
    linarith
  set n : ℕ := ⌊Y / t⌋₊ with hn_def
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hnle : (n : ℝ) ≤ Y / t := Nat.floor_le (by linarith)
  have hnlt : Y / t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨q, hq1, hq2⟩ := Real.exists_rat_abs_sub_le_and_den_le xi (by omega : 0 < n)
  have hd1 : 1 ≤ q.den := q.den_pos
  have hdpos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hd1r : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast hd1
  have hgcd : Int.gcd q.num (q.den : ℤ) = 1 := gcd_rat q
  have hqc : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hdn : (q.den : ℝ) ≤ n := by exact_mod_cast hq2
  have happ : |xi - (q.num : ℝ) / (q.den : ℝ)| ≤ 1 / ((q.den : ℝ) * ((n : ℝ) + 1)) := by
    rw [← hqc, mul_comm]
    exact hq1
  -- the denominator exceeds t, because theta is Outside
  have hdt : t < (q.den : ℝ) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h := hout q.den hd1 (by rw [Real.rpow_eq_pow]; exact hcon) q.num hgcd
    rw [Real.rpow_eq_pow] at h
    have h1 : BoxB3.dZ (theta - (q.num : ℝ) / (q.den : ℝ)) ≤
        |theta - (q.num : ℝ) / (q.den : ℝ)| := by
      have := round_le (theta - (q.num : ℝ) / (q.den : ℝ)) 0
      simpa [BoxB3.dZ] using this
    have h2 : |theta - (q.num : ℝ) / (q.den : ℝ)| ≤
        |xi - theta| + |xi - (q.num : ℝ) / (q.den : ℝ)| := by
      calc |theta - (q.num : ℝ) / (q.den : ℝ)|
          = |(xi - (q.num : ℝ) / (q.den : ℝ)) - (xi - theta)| := by ring_nf
        _ ≤ |xi - (q.num : ℝ) / (q.den : ℝ)| + |xi - theta| := abs_sub _ _
        _ = |xi - theta| + |xi - (q.num : ℝ) / (q.den : ℝ)| := add_comm _ _
    have h3 : 1 / ((q.den : ℝ) * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h4 : 1 / ((n : ℝ) + 1) < t / Y := by
      rw [div_lt_div_iff₀ (by positivity) hYpos]
      rw [div_lt_iff₀ htpos] at hnlt
      linarith
    have h5 : t / (2 * Y) + t / Y < 2 * t / Y := by
      have e1 : t / (2 * Y) + t / Y = (3 / 2) * (t / Y) := by
        field_simp
        ring
      have e2 : 2 * t / Y = 2 * (t / Y) := by ring
      rw [e1, e2]
      have : 0 < t / Y := div_pos htpos hYpos
      linarith
    linarith
  have hdY : (q.den : ℝ) ≤ Y / t := le_trans hdn hnle
  have hYtY : Y / t ≤ Y := div_le_self hYpos.le ht1
  -- NormBound at (c, d, n+1, xi, A1, A2)
  have hV := hNB q.num q.den ((n : ℝ) + 1) xi A1 A2 hd1 hgcd (by linarith) happ
    (by linarith) (by linarith)
  have hlogd0 : 0 ≤ Real.log (2 * (q.den : ℝ)) := Real.log_nonneg (by linarith)
  have hlogd : Real.log (2 * (q.den : ℝ)) ≤ H :=
    Real.log_le_log (by positivity) (by linarith)
  have hFa : 0 ≤ A1 / (q.den : ℝ) + 1 := add_nonneg (div_nonneg (by linarith) hdpos.le) zero_le_one
  have hFb : 0 ≤ A2 + (q.den : ℝ) * Real.log (2 * (q.den : ℝ)) :=
    add_nonneg (by linarith) (mul_nonneg hdpos.le hlogd0)
  have hF0 : 0 ≤ 40 * ((A1 / (q.den : ℝ) + 1) * (A2 + (q.den : ℝ) * Real.log (2 * (q.den : ℝ)))) :=
    mul_nonneg (by norm_num) (mul_nonneg hFa hFb)
  have hM : IsBound (Mxi xi A1 A2)
      (40 * ((A1 / (q.den : ℝ) + 1) * (A2 + (q.den : ℝ) * Real.log (2 * (q.den : ℝ))))) := by
    have h := Cln.isBound_det_shape (BoxB3.Vmat xi A1 A2) hV (Mxi xi A1 A2)
      (fun k1 k2 l1 l2 => Mxi_shape xi A1 A2 (k1, k2) (l1, l2))
    rwa [Real.mul_self_sqrt hF0] at h
  refine Cln.isBound_mono hM ?_
  -- arithmetic: 40 F ≤ 160 (Cb+1) Y decay
  have hFexp : (A1 / (q.den : ℝ) + 1) * (A2 + (q.den : ℝ) * Real.log (2 * (q.den : ℝ))) =
      A1 * A2 / (q.den : ℝ) + A1 * Real.log (2 * (q.den : ℝ)) + A2 +
        (q.den : ℝ) * Real.log (2 * (q.den : ℝ)) := by
    field_simp
    ring
  have hP : 0 ≤ Y / t * H := mul_nonneg (div_pos hYpos htpos).le (by linarith)
  have hQ : 0 ≤ Y * u * H := mul_nonneg (mul_nonneg hYpos.le hu0) (by linarith)
  have f1 : A1 * A2 / (q.den : ℝ) ≤ Cb * (Y / t * H) := by
    have s1 : A1 * A2 / (q.den : ℝ) ≤ A1 * A2 / t :=
      div_le_div_of_nonneg_left (by nlinarith) htpos hdt.le
    have s2 : A1 * A2 / t ≤ Cb * Y / t := div_le_div_of_nonneg_right hA12 htpos.le
    have s3 : Cb * Y / t ≤ Cb * (Y / t * H) := by
      have e : Cb * Y / t = Cb * (Y / t * 1) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hCb.le
      exact mul_le_mul_of_nonneg_left hH1 (div_pos hYpos htpos).le
    linarith
  have s23 : Cb * w * H ≤ Cb * (Y * u * H) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCb.le
    exact mul_le_mul_of_nonneg_right hwu (by linarith)
  have f2 : A1 * Real.log (2 * (q.den : ℝ)) ≤ Cb * (Y * u * H) := by
    have s1 : A1 * Real.log (2 * (q.den : ℝ)) ≤ (Cb * w) * H :=
      mul_le_mul hA1c hlogd hlogd0 (mul_nonneg hCb.le hw0)
    linarith
  have f3 : A2 ≤ Cb * (Y * u * H) := by
    have s1 : Cb * w ≤ Cb * w * H := le_mul_of_one_le_right (mul_nonneg hCb.le hw0) hH1
    linarith
  have f4 : (q.den : ℝ) * Real.log (2 * (q.den : ℝ)) ≤ Y / t * H :=
    mul_le_mul hdY hlogd hlogd0 (div_pos hYpos htpos).le
  have hYd : Y * CleanC1.decay Y L A0 = Y / t * H + Y * u * H := by
    rw [hdecay]
    ring
  rw [hYd, hFexp]
  have hm1 := mul_nonneg hCb.le hP
  have hm2 := mul_nonneg hCb.le hQ
  have key : 160 * (Cb + 1) * (Y / t * H + Y * u * H) =
      160 * (Cb * (Y / t * H)) + 160 * (Cb * (Y * u * H)) + 160 * (Y / t * H) +
        160 * (Y * u * H) := by ring
  rw [key]
  linarith [f1, f2, f3, f4, hm1, hm2, hP, hQ]

end C1P332
