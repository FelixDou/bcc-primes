import NvTargets

/-! Uniform non-vacuity. Helpers adapted from NonVacS2F704 under a fresh namespace. -/

namespace NVS2All724

open Finset

/-- `θ` at a natural number is the filtered sum over primes in `(0, n]`. -/
theorem thetaNatA724 (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p := by
  rw [Chebyshev.theta, Nat.floor_natCast]

/-- One dyadic block: `θ(2m) - θ(m) = ∑_{m < p ≤ 2m, p prime} log p`. -/
theorem thetaBlockA724 (m : ℕ) :
    Chebyshev.theta ((2 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ p ∈ Finset.Ioc m (2 * m) with p.Prime, Real.log p := by
  rw [thetaNatA724, thetaNatA724, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive (fun p => if p.Prime then Real.log (p : ℝ) else 0)
      (Nat.zero_le m) (by omega : m ≤ 2 * m)]
  ring

/-- Each prime of the block `(m, 2m]` contributes at most `log (2m)`. -/
theorem sumLogBlockA724 (m : ℕ) :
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
theorem logFourthRootA724 {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  have h1 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h2 : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.mpr h1
  have e1 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy.le
  have e2 : Real.log (Real.sqrt (Real.sqrt y)) = Real.log (Real.sqrt y) / 2 :=
    Real.log_sqrt h1.le
  have h3 := Real.log_le_sub_one_of_pos h2
  linarith

/-- The error terms of `Chebyshev.theta_ge` are below `0.18 y` once `y ≥ 50^4`. -/
theorem chebErrA724 {y : ℝ} (hy : 6250000 ≤ y) :
    Real.log (y + 1) + 2 * Real.sqrt y * Real.log y < 18 / 100 * y := by
  have hy0 : 0 < y := by linarith
  have hr0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hlog : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := logFourthRootA724 hy0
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
theorem goodBlockA724 (Q : ℕ) (hQ : 24415 ≤ Q) :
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
  have herr := chebErrA724 hy
  have hl2 := Real.log_two_gt_d9
  have hQl : (Q : ℝ) * 0.6931471803 < (Q : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left hl2 (by linarith)
  rw [hlog4] at hup
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 hlow herr
  nlinarith

/-- The Dirichlet polynomial of the indicator of `k0` at `t = 0` is `1`, when `1 ≤ k0 ≤ N`. -/
theorem dpolyIndA724 (N k0 : ℕ) (h1 : 1 ≤ k0) (h2 : k0 ≤ N) :
    ArcsMV.dpoly N (fun k => if k = k0 then (1 : ℂ) else 0) 0 = 1 := by
  unfold ArcsMV.dpoly
  simp only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
  rw [Finset.sum_ite_eq']
  simp [h1, h2]

set_option maxHeartbeats 1000000 in
/-- NonVacS2All as frozen (node n15), for every admissible saving. -/
theorem nonVacS2All : ArcsNV.NonVacS2All := by
  intro cz As Cflat hcz0 hcz1 hAs hCflat hlink
  refine ⟨1, 1 / 2, 0, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro x1
  let s := max x1 (max 1000 (max (8 * (Cflat + 1)) (4 * (Cflat + 1) / As ^ 2)))
  have hsx1 : x1 ≤ s := le_max_left _ _
  have hs1000 : 1000 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hsC : 8 * (Cflat + 1) ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsAs : 4 * (Cflat + 1) / As ^ 2 ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hs0 : 0 ≤ s := by linarith
  have hsA : 4 * (Cflat + 1) ≤ s * As ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hAs)).mp hsAs
  have hhalf : 1 + s * (1 / 2) + (s * (1 / 2)) ^ 2 / 2 ≤ Real.exp (s * (1 / 2)) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hhalfBound : s + s * Cflat ≤ Real.exp (s * (1 / 2)) := by
    have h := mul_nonneg hs0 (sub_nonneg.mpr hsC)
    nlinarith
  have hAsExp : 2 * (s + s * Cflat) < Real.exp (s * As) := by
    have h := mul_le_mul_of_nonneg_right hsA hs0
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hs0 hAs.le)
    nlinarith [mul_nonneg hs0 hAs.le]
  -- elementary bounds on `exp`
  have hLpos : 0 < Real.exp s := Real.exp_pos s
  have hL1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have hx1 : Real.exp s + 1 ≤ Real.exp (Real.exp s) := Real.add_one_le_exp _
  have hE : 1 + s * Cflat + (s * Cflat) ^ 2 / 2 ≤ Real.exp (s * Cflat) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have hEpos : 0 < Real.exp (s * Cflat) := Real.exp_pos _
  have hEC : 1000 ≤ s * Cflat := by nlinarith
  have hE2 : 500000 ≤ Real.exp (s * Cflat) := by nlinarith
  -- `Q = ⌈exp (Cflat s) / 2⌉₊`
  set Q : ℕ := ⌈Real.exp (s * Cflat) / 2⌉₊ with hQdef
  have hQ1 : Real.exp (s * Cflat) / 2 ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ2 : (Q : ℝ) < Real.exp (s * Cflat) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQbig : 24415 ≤ Q := by
    have h : (24415 : ℝ) ≤ (Q : ℝ) := by nlinarith
    exact_mod_cast h
  obtain ⟨m, hQm, hm128, hblock⟩ := goodBlockA724 Q hQbig
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have h : (0 : ℕ) < m := by omega
    exact_mod_cast h
  have hQm' : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hQm
  have hm128' : (m : ℝ) ≤ 128 * (Q : ℝ) := by exact_mod_cast hm128
  -- `log (2m) ≤ (Cflat + 1) s` from the ceiling and the dyadic block bound.
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ s + s * Cflat := by
    have h : 2 * (m : ℝ) ≤ Real.exp (s + s * Cflat) := by
      rw [Real.exp_add]
      have h256 : (256 : ℝ) ≤ Real.exp s := by linarith
      nlinarith
    calc Real.log (2 * (m : ℝ)) ≤ Real.log (Real.exp (s + s * Cflat)) :=
          Real.log_le_log (by positivity) h
      _ = s + s * Cflat := Real.log_exp _
  have hlogm : Real.log (m : ℝ) ≤ s + s * Cflat := by
    have h : Real.log (m : ℝ) ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hm0 (by linarith)
    linarith
  -- the prime set and its size
  set Pset : Finset ℕ := (Finset.Ioc m (2 * m)).filter Nat.Prime with hPset
  have hcount : (m : ℝ) / 2 < (Pset.card : ℝ) * Real.log (2 * (m : ℝ)) := by
    have h1 := thetaBlockA724 m
    have h2 := sumLogBlockA724 m
    linarith
  have hcard0 : (0 : ℝ) ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
  have hkey : (m : ℝ) < (Pset.card : ℝ) * Real.exp (s * As) := by
    have h : 2 * Real.log (2 * (m : ℝ)) ≤ Real.exp (s * As) := by linarith
    nlinarith
  -- `N' = x^{1/6}` and the support point `k0 = ⌊N'⌋₊ + 1` of `β`
  obtain ⟨N', hN'def⟩ : ∃ N' : ℝ, N' = Real.exp (Real.exp s) ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  have hN'1 : 1 ≤ N' := by
    rw [hN'def]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hN'0 : 0 < N' := by linarith
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, k0 = ⌊N'⌋₊ + 1 := ⟨_, rfl⟩
  have hk0lt : N' < (k0 : ℝ) := by
    rw [hk0]
    push_cast
    exact Nat.lt_floor_add_one N'
  have hk0le2 : (k0 : ℝ) ≤ 2 * N' := by
    rw [hk0]
    push_cast
    have h := Nat.floor_le hN'0.le
    linarith
  have hk0floor : k0 ≤ ⌊2 * N'⌋₊ := Nat.le_floor hk0le2
  have hk01 : 1 ≤ k0 := by omega
  refine ⟨Real.exp (Real.exp s), by linarith, Real.exp (Real.exp s), (m : ℝ), 0, N', Pset,
    fun _ => 1, fun k => if k = k0 then (1 : ℂ) else 0, {0}, fun _ => 0, le_refl _,
    Real.exp_pos _, (one_mul _).ge, ?_, ?_, ?_, ?_, hN'def.ge, ?_, ?_, ?_, ?_,
    Finset.singleton_nonempty 0, ⟨k0, ?_⟩, ?_⟩
  · -- `L^Cflat ≤ 2 P`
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
  · -- `β` is supported on `(N', 2N']`
    intro k hk
    dsimp only at hk
    split_ifs at hk with hkk
    · rw [hkk]
      exact ⟨hk0lt, hk0le2⟩
    · exact absurd rfl hk
  · -- `|β k| ≤ L^0 = 1`
    intro k
    rw [Real.rpow_zero]
    dsimp only
    split_ifs <;> simp
  · -- the witness `t = 0` for `n = 0`
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    refine ⟨0, by simp, by simp, ?_, ?_⟩
    · rw [abs_zero, Real.log_exp]
      positivity
    · rw [Real.log_exp, ← Real.exp_mul, mul_neg, Real.exp_neg]
      have hPs : ArcsMV.Ps (m : ℝ) Pset (fun _ => 1) (0 + 0) =
          ((m : ℂ))⁻¹ * (Pset.card : ℂ) := by
        simp [ArcsMV.Ps]
      rw [hPs, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
        inv_mul_eq_div, lt_div_iff₀ hm0, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos (s * As))]
      linarith
  · -- `τ n ∈ [n, n+1]`
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    simp
  · -- `β k0 ≠ 0`
    simp
  · -- the left side of `S2Body`'s conclusion is positive
    rw [Finset.sum_singleton]
    dsimp only
    rw [dpolyIndA724 ⌊2 * N'⌋₊ k0 hk01 hk0floor, mul_one]
    have hne : ((N' : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hN'0.ne')
    exact pow_pos (norm_pos_iff.mpr hne) 2

end NVS2All724
