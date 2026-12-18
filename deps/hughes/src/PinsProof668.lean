import MvPlan

/-!
# Proofs of the pins `PinDpoly`, `PinCpow`, `PinPs`, `PinInt` and `NonVacA` (MeanValue)

the paper lines 1062, 1100, 1111. Each `theorem` below has as its type exactly one closed `Prop` of
`MvPlan.lean` (sha256 `069bf1b4...`), and assumes nothing.

Key fact used throughout: for `n ≥ 1`, `Complex.cpow_def` gives `(n : ℂ) ^ ((t : ℂ) * I) = exp (log n * (t * I))`,
and `Complex.log n = Real.log n` (`Complex.natCast_log`), so `n^{it} = exp (i (t log n))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PinsProof668

open Complex ArcsMV MeasureTheory

/-- `n^{it} = exp (i (log n · t))` for `n ≥ 1` (here `n ≠ 0`, so `cpow_def` takes its `exp ∘ log` branch). -/
theorem natCast_cpow_eq_exp (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) = cexp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [cpow_def, ite_eq_right hn0, ← natCast_log, Complex.ofReal_mul]
  congr 1
  ring

/-- The same with the literal `(2 : ℂ)`. -/
theorem two_cpow (x : ℝ) : (2 : ℂ) ^ ((x : ℂ) * I) = cexp (((Real.log 2 * x : ℝ) : ℂ) * I) := by
  have h := natCast_cpow_eq_exp 2 (by norm_num) x
  simp only [Nat.cast_ofNat] at h
  exact h

theorem log_two_ne_zero : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'

theorem Icc_one_two : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- `dpoly 2 a t = a 1 + a 2 · 2^{it}`. -/
theorem dpoly_two (a : ℕ → ℂ) (t : ℝ) :
    dpoly 2 a t = a 1 + a 2 * (2 : ℂ) ^ ((t : ℂ) * I) := by
  unfold dpoly
  rw [Icc_one_two, Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, one_cpow, mul_one, Nat.cast_ofNat]

/-! ## PinDpoly -/

theorem pinDpoly : ArcsMVPlan.PinDpoly := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `Finset.Icc 1 0 = ∅`
    intro a t
    unfold dpoly
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
  · -- `Finset.Icc 1 1 = {1}` and `1 ^ z = 1`
    intro a t
    unfold dpoly
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_cpow, mul_one]
  · -- `t = 0`: `2^0 = 1`
    rw [dpoly_two]
    simp only [Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_zero, zero_mul, cpow_zero]
    norm_num
  · -- `t = 2π / log 2`: `2^{it} = exp (2πi) = 1`
    rw [dpoly_two, two_cpow]
    have e : Real.log 2 * (2 * Real.pi / Real.log 2) = 2 * Real.pi := by
      field_simp [log_two_ne_zero]
    rw [e]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    norm_num
  · -- `t = π / (2 log 2)`: `2^{it} = exp (πi/2) = i`
    rw [dpoly_two, two_cpow]
    have e : Real.log 2 * (Real.pi / (2 * Real.log 2)) = Real.pi / 2 := by
      field_simp [log_two_ne_zero]
    rw [e]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]

/-! ## PinCpow -/

theorem pinCpow : ArcsMVPlan.PinCpow := by
  intro n t hn
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := Complex.norm_cpow_eq_rpow_re_of_pos hpos ((t : ℂ) * I)
  rw [Complex.ofReal_natCast] at h
  rw [h]
  simp

/-! ## PinPs -/

theorem sum_two_three (v : ℕ → ℂ) (t : ℝ) :
    ∑ p ∈ ({2, 3} : Finset ℕ), v p * (p : ℂ) ^ ((t : ℂ) * I) =
      v 2 * (2 : ℂ) ^ ((t : ℂ) * I) + v 3 * (3 : ℂ) ^ ((t : ℂ) * I) := by
  rw [Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_ofNat]

theorem pinPs : ArcsMVPlan.PinPs := by
  refine ⟨?_, ?_, ?_⟩
  · -- `Ps 4 {2,3} (v_p = p) 0 = (2 + 3)/4`
    unfold Ps
    rw [sum_two_three]
    simp only [Nat.cast_ofNat, Complex.ofReal_zero, zero_mul, cpow_zero, mul_one]
    norm_num
  · -- `Ps 2 {2,3} (1_{p=2}) (π / log 2) = 2⁻¹ · exp (πi) = -1/2`
    unfold Ps
    rw [sum_two_three, two_cpow]
    have e : Real.log 2 * (Real.pi / Real.log 2) = Real.pi := by
      field_simp [log_two_ne_zero]
    rw [e, Complex.exp_pi_mul_I]
    norm_num
  · intro P t v
    unfold Ps
    rw [sum_two_three]

/-! ## PinInt -/

/-- `t ↦ dpoly N a t` is continuous: each `t ↦ n^{it}` with `n ≥ 1` is `const_cpow` of a continuous map. -/
theorem dpoly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  have e : dpoly N a = fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((s : ℂ) * I) := by
    funext s
    rfl
  rw [e]
  refine continuous_finsetSum _ (fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul
    ((Complex.continuous_ofReal.mul continuous_const).const_cpow (Or.inl hn0))

theorem pinInt : ArcsMVPlan.PinInt := by
  intro N a T0 T hT
  have hcont : Continuous (fun t => ‖dpoly N a t‖ ^ 2) := ((dpoly_continuous N a).norm).pow 2
  refine ⟨?_, hcont.integrableOn_Icc⟩
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]

/-! ## NonVacA -/

/-- `|1 + 2^{it}|² = 2 + 2 cos (t log 2)`. -/
theorem norm_sq_dpoly_two_one (t : ℝ) :
    ‖dpoly 2 (fun _ => (1 : ℂ)) t‖ ^ 2 = 2 + 2 * Real.cos (Real.log 2 * t) := by
  rw [dpoly_two, two_cpow, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.add_im,
    Complex.one_im, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq (Real.log 2 * t)

/-- An antiderivative of `2 + 2 cos (t log 2)`. -/
theorem hasDerivAt_F (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * t + 2 * Real.sin (Real.log 2 * t) / Real.log 2)
      (2 + 2 * Real.cos (Real.log 2 * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log 2 * t) (Real.log 2 * 1) x :=
    (hasDerivAt_id x).const_mul (Real.log 2)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (Real.log 2 * t))
      (Real.cos (Real.log 2 * x) * (Real.log 2 * 1)) x :=
    (Real.hasDerivAt_sin (Real.log 2 * x)).comp x h1
  have h3 : HasDerivAt (fun t : ℝ => 2 * t + 2 * Real.sin (Real.log 2 * t) / Real.log 2)
      (2 * 1 + 2 * (Real.cos (Real.log 2 * x) * (Real.log 2 * 1)) / Real.log 2) x :=
    ((hasDerivAt_id x).const_mul 2).add ((h2.const_mul 2).div_const (Real.log 2))
  convert h3 using 1
  field_simp [log_two_ne_zero]

/-- `x + 2 sin x ≥ 0` for `x = T log 2 ≥ 0`, in the form `T ≤ 2T + 2 sin (T log 2) / log 2`. -/
theorem aux_ineq (T : ℝ) (hT : 0 ≤ T) :
    T ≤ 2 * T + 2 * Real.sin (Real.log 2 * T) / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx0 : 0 ≤ Real.log 2 * T := mul_nonneg hl.le hT
  have key : -(Real.log 2 * T) ≤ 2 * Real.sin (Real.log 2 * T) := by
    rcases le_or_gt (Real.log 2 * T) Real.pi with h | h
    · have := Real.sin_nonneg_of_nonneg_of_le_pi hx0 h
      linarith
    · have := Real.neg_one_le_sin (Real.log 2 * T)
      have := Real.pi_gt_three
      linarith
  have h2 : -T ≤ 2 * Real.sin (Real.log 2 * T) / Real.log 2 := by
    rw [le_div_iff₀ hl]
    linarith
  linarith

theorem nonVacA : ArcsMVPlan.NonVacA := by
  refine ⟨?_, ?_⟩
  · -- `N = 1`: the integrand is the constant `‖a 1‖²`
    intro a T0 T
    have h1 : ∀ t : ℝ, dpoly 1 a t = a 1 := pinDpoly.2.1 a
    simp only [h1]
    rw [intervalIntegral.integral_const, Finset.Icc_self, Finset.sum_singleton, smul_eq_mul]
    ring
  · -- `N = 2`, `a = 1`: `∫_0^T (2 + 2 cos (t log 2)) dt = 2T + 2 sin (T log 2)/log 2 ≥ T`
    intro T hT
    simp only [norm_sq_dpoly_two_one]
    have hint : (∫ t in (0 : ℝ)..T, (2 + 2 * Real.cos (Real.log 2 * t))) =
        (2 * T + 2 * Real.sin (Real.log 2 * T) / Real.log 2) -
          (2 * 0 + 2 * Real.sin (Real.log 2 * 0) / Real.log 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_F x)
        (by apply Continuous.intervalIntegrable; fun_prop)
    have hs : (∑ _n ∈ Finset.Icc 1 2, ‖(1 : ℂ)‖ ^ 2) = (2 : ℝ) := by
      rw [Icc_one_two, Finset.sum_pair (by norm_num)]
      simp only [norm_one, one_pow]
      norm_num
    rw [hint, hs]
    simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
    have := aux_ineq T hT
    linarith

end PinsProof668
