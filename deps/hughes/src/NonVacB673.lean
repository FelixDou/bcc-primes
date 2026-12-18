import MvPlan

/-!
# NonVacB (node n35; the paper lines 1100-1107), proved from Mathlib's Chebyshev bounds

Witnesses: `As = 1`, `B = 1`, `ϑ = 1/2`, `Cflat = 5`, `cX = 1`. For `x1` take `s ≥ max 100 x1`,
`L = exp s`, `x = exp L`, `X = x`, `u = 0`, `v ≡ 1`, `S = {0}` with witness `t = 0`,
`Q = ⌈exp (5 s) / 2⌉₊`, and `P = m` where `m ∈ [Q, 128 Q]` is a dyadic block `(m, 2m]` with
`θ(2m) - θ(m) > m/2`, found by pigeonhole over the eight blocks `(2^i Q, 2^{i+1} Q]`, `i < 8`
(`exists_good_block`). `Pset` is the set of primes in `(m, 2m]`, which lie in `[m, 2m)` because
`2m` is even and `m ≥ 2`.

Only Mathlib inputs about primes: `Chebyshev.theta_ge` (lower bound at `256 Q`) and
`Chebyshev.theta_le_log4_mul_x` (upper bound at `Q`).
-/

namespace NVB673

open Finset

/-- `θ` at a natural number is the filtered sum over primes in `(0, n]`. -/
theorem theta_natCast (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p := by
  rw [Chebyshev.theta, Nat.floor_natCast]

/-- One dyadic block: `θ(2m) - θ(m) = ∑_{m < p ≤ 2m, p prime} log p`. -/
theorem theta_block (m : ℕ) :
    Chebyshev.theta ((2 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ p ∈ Finset.Ioc m (2 * m) with p.Prime, Real.log p := by
  rw [theta_natCast, theta_natCast, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive (fun p => if p.Prime then Real.log (p : ℝ) else 0)
      (Nat.zero_le m) (by omega : m ≤ 2 * m)]
  ring

/-- Each prime of the block contributes at most `log (2m)`. -/
theorem sum_log_block_le (m : ℕ) :
    ∑ p ∈ Finset.Ioc m (2 * m) with p.Prime, Real.log p ≤
      ((Finset.Ioc m (2 * m)).filter Nat.Prime).card * Real.log (2 * (m : ℝ)) := by
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  apply Real.log_le_log
  · exact_mod_cast hp.2.pos
  · have h : p ≤ 2 * m := hp.1.2
    exact_mod_cast h

/-- `log y ≤ 4 y^{1/4}`, written with square roots. -/
theorem log_le_four_sqrt_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  have h1 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h2 : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.mpr h1
  have e1 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy.le
  have e2 : Real.log (Real.sqrt (Real.sqrt y)) = Real.log (Real.sqrt y) / 2 :=
    Real.log_sqrt h1.le
  have h3 := Real.log_le_sub_one_of_pos h2
  linarith

/-- The error terms of `Chebyshev.theta_ge` are below `0.18 y` once `y ≥ 50^4`. -/
theorem err_lt {y : ℝ} (hy : 6250000 ≤ y) :
    Real.log (y + 1) + 2 * Real.sqrt y * Real.log y < 18 / 100 * y := by
  have hy0 : 0 < y := by linarith
  have hr0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hlog : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := log_le_four_sqrt_sqrt hy0
  set r := Real.sqrt y with hr
  set w := Real.sqrt r with hw
  have hrw : r = w ^ 2 := (Real.sq_sqrt hr0).symm
  have hyr : y = r ^ 2 := (Real.sq_sqrt hy0.le).symm
  have hr2500 : 2500 ≤ r := by
    have h : Real.sqrt (2500 ^ 2) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hw50 : 50 ≤ w := by
    have h : Real.sqrt (50 ^ 2) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (y + 1) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) hy0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hprod : r * Real.log y ≤ r * (4 * w) := mul_le_mul_of_nonneg_left hlog hr0
  have hrw3 : r * w = w ^ 3 := by rw [hrw]; ring
  have hy4 : y = w ^ 4 := by rw [hyr, hrw]; ring
  have hw0 : 0 ≤ w := by linarith
  have hw3 : 2500 * w ≤ w ^ 3 := by
    have h : 0 ≤ w * (w - 50) * (w + 50) :=
      mul_nonneg (mul_nonneg hw0 (by linarith)) (by linarith)
    nlinarith
  have hw4 : 50 * w ^ 3 ≤ w ^ 4 := by
    have h : 0 ≤ w ^ 3 * (w - 50) := mul_nonneg (pow_nonneg hw0 3) (by linarith)
    nlinarith
  nlinarith

/-- Pigeonhole over the eight dyadic blocks `(2^i Q, 2^{i+1} Q]`, `i < 8`: one block carries
`θ`-mass more than half its left end point. -/
theorem exists_good_block (Q : ℕ) (hQ : 24415 ≤ Q) :
    ∃ m : ℕ, Q ≤ m ∧ m ≤ 128 * Q ∧
      (m : ℝ) / 2 < Chebyshev.theta ((2 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) := by
  by_contra H
  simp only [not_exists, not_and, not_lt] at H
  have h0 := H Q le_rfl (by omega)
  have h1 := H (2 * Q) (by omega) (by omega)
  have h2 := H (4 * Q) (by omega) (by omega)
  have h3 := H (8 * Q) (by omega) (by omega)
  have h4 := H (16 * Q) (by omega) (by omega)
  have h5 := H (32 * Q) (by omega) (by omega)
  have h6 := H (64 * Q) (by omega) (by omega)
  have h7 := H (128 * Q) (by omega) (by omega)
  rw [show 2 * (2 * Q) = 4 * Q by ring] at h1
  rw [show 2 * (4 * Q) = 8 * Q by ring] at h2
  rw [show 2 * (8 * Q) = 16 * Q by ring] at h3
  rw [show 2 * (16 * Q) = 32 * Q by ring] at h4
  rw [show 2 * (32 * Q) = 64 * Q by ring] at h5
  rw [show 2 * (64 * Q) = 128 * Q by ring] at h6
  rw [show 2 * (128 * Q) = 256 * Q by ring] at h7
  have hlow := Chebyshev.theta_ge (256 * Q)
  have hup := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) Q)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hQr : (24415 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hy : (6250000 : ℝ) ≤ ((256 * Q : ℕ) : ℝ) := by push_cast; linarith
  have herr := err_lt hy
  have hl2 := Real.log_two_gt_d9
  have hQl : (Q : ℝ) * 0.6931471803 < (Q : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left hl2 (by linarith)
  rw [hlog4] at hup
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 hlow herr
  nlinarith

/-- NonVacB as frozen (node n35). -/
theorem nonVacB : ArcsMVPlan.NonVacB := by
  refine ⟨1, 1, 1 / 2, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro x1
  obtain ⟨s, hs100, hsx1⟩ : ∃ s : ℝ, 100 ≤ s ∧ x1 ≤ s :=
    ⟨max 100 x1, le_max_left _ _, le_max_right _ _⟩
  -- elementary bounds on `exp`
  have hLpos : 0 < Real.exp s := Real.exp_pos s
  have hL1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have hx1 : Real.exp s + 1 ≤ Real.exp (Real.exp s) := Real.add_one_le_exp _
  have hLq : 1 + s + s ^ 2 / 2 ≤ Real.exp s := Real.quadratic_le_exp_of_nonneg (by linarith)
  have hsq : 100 * s ≤ s ^ 2 := by nlinarith
  have hL51 : 1 + 51 * s ≤ Real.exp s := by nlinarith
  have hhalf : 1 + s * (1 / 2) + (s * (1 / 2)) ^ 2 / 2 ≤ Real.exp (s * (1 / 2)) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hE : 1 + s * 5 + (s * 5) ^ 2 / 2 ≤ Real.exp (s * 5) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hEpos : 0 < Real.exp (s * 5) := Real.exp_pos _
  -- `Q = ⌈exp (5 s) / 2⌉₊`
  set Q : ℕ := ⌈Real.exp (s * 5) / 2⌉₊ with hQdef
  have hQ1 : Real.exp (s * 5) / 2 ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ2 : (Q : ℝ) < Real.exp (s * 5) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQbig : 24415 ≤ Q := by
    have h : (24415 : ℝ) ≤ (Q : ℝ) := by nlinarith
    exact_mod_cast h
  obtain ⟨m, hQm, hm128, hblock⟩ := exists_good_block Q hQbig
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have h : (0 : ℕ) < m := by omega
    exact_mod_cast h
  have hQm' : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hQm
  have hm128' : (m : ℝ) ≤ 128 * (Q : ℝ) := by exact_mod_cast hm128
  -- `log (2m) ≤ 6 s`, since `2m ≤ 256 Q ≤ 256 exp (5 s) ≤ exp s * exp (5 s)`
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ s + s * 5 := by
    have h : 2 * (m : ℝ) ≤ Real.exp (s + s * 5) := by
      rw [Real.exp_add]
      have h256 : (256 : ℝ) ≤ Real.exp s := by linarith
      nlinarith
    calc Real.log (2 * (m : ℝ)) ≤ Real.log (Real.exp (s + s * 5)) :=
          Real.log_le_log (by positivity) h
      _ = s + s * 5 := Real.log_exp _
  have hlogm : Real.log (m : ℝ) ≤ s + s * 5 := by
    have h : Real.log (m : ℝ) ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hm0 (by linarith)
    linarith
  -- the prime set and its size
  set Pset : Finset ℕ := (Finset.Ioc m (2 * m)).filter Nat.Prime with hPset
  have hcount : (m : ℝ) / 2 < (Pset.card : ℝ) * Real.log (2 * (m : ℝ)) := by
    have h1 := theta_block m
    have h2 := sum_log_block_le m
    linarith
  have hcard0 : (0 : ℝ) ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
  have hkey : (m : ℝ) < (Pset.card : ℝ) * Real.exp s := by
    have h : 2 * Real.log (2 * (m : ℝ)) ≤ Real.exp s := by linarith
    nlinarith
  refine ⟨Real.exp (Real.exp s), by linarith, Real.exp (Real.exp s), (m : ℝ), 0, Pset,
    fun _ => 1, {0}, le_refl _, Real.exp_pos _, (one_mul _).ge, ?_, ?_, ?_, ?_, ?_,
    Finset.singleton_nonempty 0⟩
  · -- `L^5 ≤ 2 P`
    rw [Real.log_exp, ← Real.exp_mul]
    linarith
  · -- `log P ≤ L^(1/2)`
    rw [Real.log_exp, ← Real.exp_mul]
    nlinarith
  · -- `Pset` consists of primes in `[P, 2P)`
    intro p hp
    rw [hPset, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hmp, hp2m⟩, hpp⟩ := hp
    have hne : p ≠ 2 * m := by
      rintro rfl
      have h := hpp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 m)
      omega
    have hlt : p < 2 * m := lt_of_le_of_ne hp2m hne
    refine ⟨hpp, ?_, ?_⟩
    · exact_mod_cast hmp.le
    · exact_mod_cast hlt
  · -- `|v p| ≤ 1`
    intro p
    simp
  · -- the witness `t = 0` for `n = 0`
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    refine ⟨0, by simp, by simp, ?_, ?_⟩
    · rw [abs_zero, Real.log_exp]
      positivity
    · rw [Real.log_exp, Real.rpow_neg_one]
      have hPs : ArcsMV.Ps (m : ℝ) Pset (fun _ => 1) (0 + 0) =
          ((m : ℂ))⁻¹ * (Pset.card : ℂ) := by
        simp [ArcsMV.Ps]
      rw [hPs, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
        inv_mul_eq_div, lt_div_iff₀ hm0, inv_mul_eq_div, div_lt_iff₀ hLpos]
      linarith

end NVB673
