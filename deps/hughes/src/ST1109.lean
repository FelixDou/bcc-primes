import Cof2VrB

/-!
# ST1109: a proof of the frozen `Cof2VrB.SmoothTail` from `Cof2VrB.CZPoly` (Cofactor2)

Rankin's trick with `σ = 1/log Z = L^{-(1-κ)}`: the tail of the smooth sum beyond `E = x^{1/100}` is at most
`E^{-σ} ∑_{e ∣ P(t)} e^σ/φ(e) = exp(-L^κ/100) ∏_{p ≤ t} (1 + p^σ/(p-1)) ≤ exp(-L^κ/100) cZ(t)^3`,
and `cZ(t) ≤ cZ(Z) ≤ C L^2` by `CZPoly`.
-/

namespace ST1109

open Filter Asymptotics Finset Cof2Plan

/-- Eventually `(log x)^B ≤ exp((log x)^s / 100)`, every real `B`, `s > 0`. -/
theorem logpow_le_exp (B s : ℝ) (hs : 0 < s) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Real.log x ^ B ≤ Real.exp (Real.log x ^ s / 100) := by
  have hB1 : 0 < |B| + 1 := by positivity
  have hc : (0:ℝ) < 1 / (100 * (|B| + 1)) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hs).bound hc
  have h2 : ∀ᶠ u : ℝ in atTop, u ^ B ≤ Real.exp (u ^ s / 100) := by
    filter_upwards [h1, eventually_ge_atTop (1:ℝ)] with u hu hu1
    have hu0 : 0 < u := by linarith
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hpow0 : 0 ≤ u ^ s := Real.rpow_nonneg hu0.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] at hu
    rw [Real.rpow_def_of_pos hu0]
    apply Real.exp_le_exp.mpr
    have hB : Real.log u * B ≤ Real.log u * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hlog0
    have h3 : Real.log u * |B| ≤ (1 / (100 * (|B| + 1)) * u ^ s) * |B| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg B)
    have h5 : 1 / (100 * (|B| + 1)) * |B| ≤ 1 / 100 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg B]
    have h4 : (1 / (100 * (|B| + 1)) * u ^ s) * |B| ≤ u ^ s / 100 := by
      calc (1 / (100 * (|B| + 1)) * u ^ s) * |B| = (1 / (100 * (|B| + 1)) * |B|) * u ^ s := by ring
        _ ≤ (1 / 100) * u ^ s := mul_le_mul_of_nonneg_right h5 hpow0
        _ = u ^ s / 100 := by ring
    linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually h2)
  exact ⟨x0, hx0⟩

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  refine Finset.prod_nonneg (fun p hp => ?_)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem cZ_mono {w Z : ℝ} (h : w ≤ Z) : Rough.cZ w ≤ Rough.cZ Z := by
  unfold Rough.cZ
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono h)⟩, hp.2⟩
  · intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    apply div_nonneg <;> linarith
  · intro p hp _
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    rw [le_div_iff₀ (by linarith)]
    linarith

theorem sqf_primorial (n : ℕ) : Squarefree (primorial n) := by
  unfold primorial
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have hc : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hpq
    simp only [Function.onFun]
    exact Nat.coprime_iff_isRelPrime.mp hc
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact hp'.prime.squarefree

theorem pf_primorial (n : ℕ) : (primorial n).primeFactors = (range (n + 1)).filter Nat.Prime := by
  unfold primorial
  exact Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2)

theorem dvd_primorial_iff (n e : ℕ) :
    e ∣ primorial n ↔ Squarefree e ∧ ∀ p ∈ e.primeFactors, p ≤ n := by
  constructor
  · intro h
    refine ⟨Squarefree.squarefree_of_dvd h (sqf_primorial n), fun p hp => ?_⟩
    have hp2 : p ∈ (primorial n).primeFactors :=
      Nat.primeFactors_mono h (primorial_pos n).ne' hp
    rw [pf_primorial] at hp2
    have := (Finset.mem_filter.mp hp2).1
    rw [Finset.mem_range] at this
    omega
  · rintro ⟨hsq, hle⟩
    have h1 := Nat.prod_primeFactors_of_squarefree hsq
    have h2 := Nat.prod_primeFactors_of_squarefree (sqf_primorial n)
    rw [← h1, ← h2, pf_primorial]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hle p hp; omega, Nat.prime_of_mem_primeFactors hp⟩

/-- `e ↦ e^σ/φ(e)` as an arithmetic function. -/
noncomputable def fsig (σ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun e => (e : ℝ) ^ σ / (e.totient : ℝ), by simp⟩

theorem fsig_apply (σ : ℝ) (e : ℕ) : fsig σ e = (e : ℝ) ^ σ / (e.totient : ℝ) := rfl

theorem fsig_mult (σ : ℝ) : (fsig σ).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [fsig_apply]; simp
  · intro m n hmn
    rw [fsig_apply, fsig_apply, fsig_apply, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.totient_mul hmn, Nat.cast_mul,
      mul_div_mul_comm]

/-- `∑_{e ∣ P(n)} e^σ/φ(e) = ∏_{p ≤ n} (1 + p^σ/(p-1))`. -/
theorem sum_rpow_div (n : ℕ) (σ : ℝ) :
    ∑ e ∈ (primorial n).divisors, (e : ℝ) ^ σ / (e.totient : ℝ) =
      ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) := by
  have h := (fsig_mult σ).prodPrimeFactors_one_add_of_squarefree (sqf_primorial n)
  rw [pf_primorial] at h
  simp only [fsig_apply] at h
  rw [← h]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [Nat.totient_prime (Finset.mem_filter.mp hp).2,
    Nat.cast_sub (Finset.mem_filter.mp hp).2.one_lt.le, Nat.cast_one]

theorem abs_mu_le (e : ℕ) : |mu e| ≤ 1 := by
  unfold mu
  rw [← Int.cast_abs]
  have := ArithmeticFunction.abs_moebius_le_one (n := e)
  exact_mod_cast this

/-- The truncated smooth sum is the restriction of the complete one to `e ≤ E` (for `x ≥ 1`). -/
theorem vr_eq (x : ℝ) (hx : 1 ≤ x) (fa : ℕ) (ν : ℤ) (t : ℝ) (r N : ℕ) :
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N =
      (((∑ e ∈ ((primorial ⌊t⌋₊).divisors.filter
          (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N)).filter
            (fun e : ℕ => (e : ℝ) ≤ x ^ (1 / 100 : ℝ)),
          mu e / (e.totient : ℝ)) : ℝ) : ℂ) := by
  classical
  have hEQ : x ^ (1 / 100 : ℝ) ≤ x ^ (9 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hreal : ∑ y ∈ (Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊).filter (fun y : ℕ => r ∣ y ∧ Nat.Coprime y N),
      muE x fa ν t y / (y.totient : ℝ) =
      ∑ e ∈ ((primorial ⌊t⌋₊).divisors.filter
          (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N)).filter
            (fun e : ℕ => (e : ℝ) ≤ x ^ (1 / 100 : ℝ)),
          mu e / (e.totient : ℝ) := by
    unfold muE
    simp only [ite_div, zero_div]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext (fun y => ?_)) (fun _ _ => rfl)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_divisors]
    unfold Pfr
    constructor
    · rintro ⟨⟨⟨h1, hQ⟩, hr, hN⟩, ⟨hsq, hM, hp⟩, hE⟩
      refine ⟨⟨⟨?_, (primorial_pos _).ne'⟩, hM, hr, hN⟩, hE⟩
      refine (dvd_primorial_iff _ _).mpr ⟨hsq, fun p hpp => ?_⟩
      have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hpp).ne_zero
      exact (Nat.le_floor_iff' hp0).mpr (hp p hpp)
    · rintro ⟨⟨⟨hd, hP⟩, hM, hr, hN⟩, hE⟩
      have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hd (primorial_pos _)
      obtain ⟨hsq, hle⟩ := (dvd_primorial_iff _ _).mp hd
      refine ⟨⟨⟨hy0, ?_⟩, hr, hN⟩, ⟨hsq, hM, fun p hpp => ?_⟩, hE⟩
      · exact Nat.le_floor (le_trans hE hEQ)
      · have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hpp).ne_zero
        exact (Nat.le_floor_iff' hp0).mp (hle p hpp)
  unfold TypeI.Vr
  rw [← hreal]
  push_cast
  rfl

/-- Rankin: for `x ≥ 1`, `σ ≥ 0`, the tail is at most `E^{-σ} ∑_{e ∣ P(t)} e^σ/φ(e)`. -/
theorem tail_le (x : ℝ) (hx : 1 ≤ x) (fa : ℕ) (ν : ℤ) (t : ℝ) (r N : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N -
          (((∑ e ∈ (primorial ⌊t⌋₊).divisors.filter
              (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N),
              mu e / (e.totient : ℝ)) : ℝ) : ℂ)‖ ≤
      (x ^ (1 / 100 : ℝ)) ^ (-σ) * ∑ e ∈ (primorial ⌊t⌋₊).divisors, (e : ℝ) ^ σ / (e.totient : ℝ) := by
  classical
  rw [vr_eq x hx fa ν t r N, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set E := x ^ (1 / 100 : ℝ) with hEdef
  have hE0 : 0 < E := Real.rpow_pos_of_pos (by linarith) _
  set D := (primorial ⌊t⌋₊).divisors.filter
    (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N) with hD
  have hsplit := Finset.sum_filter_add_sum_filter_not D (fun e : ℕ => (e : ℝ) ≤ E)
    (fun e => mu e / (e.totient : ℝ))
  have hdiff : ∑ e ∈ D.filter (fun e : ℕ => (e : ℝ) ≤ E), mu e / (e.totient : ℝ) -
      ∑ e ∈ D, mu e / (e.totient : ℝ) =
      -∑ e ∈ D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), mu e / (e.totient : ℝ) := by
    rw [← hsplit]; ring
  rw [hdiff, abs_neg]
  have hsub : D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E) ⊆ (primorial ⌊t⌋₊).divisors :=
    fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  calc |∑ e ∈ D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), mu e / (e.totient : ℝ)|
      ≤ ∑ e ∈ D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), |mu e / (e.totient : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), ((e : ℝ) ^ σ * E ^ (-σ)) / (e.totient : ℝ) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have hlt : E < (e : ℝ) := lt_of_not_ge (Finset.mem_filter.mp he).2
        have he0 : (0 : ℝ) < (e : ℝ) := lt_trans hE0 hlt
        have hphi : (0 : ℝ) ≤ (e.totient : ℝ) := Nat.cast_nonneg _
        rw [abs_div, abs_of_nonneg hphi]
        apply div_le_div_of_nonneg_right _ hphi
        have h1 : 1 ≤ (e : ℝ) ^ σ * E ^ (-σ) := by
          rw [Real.rpow_neg hE0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hE0 σ)]
          exact Real.rpow_le_rpow hE0.le hlt.le hσ
        linarith [abs_mu_le e]
    _ ≤ ∑ e ∈ (primorial ⌊t⌋₊).divisors, ((e : ℝ) ^ σ * E ^ (-σ)) / (e.totient : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => ?_)
        have : (0 : ℝ) ≤ (e : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have : (0 : ℝ) ≤ E ^ (-σ) := Real.rpow_nonneg hE0.le _
        positivity
    _ = E ^ (-σ) * ∑ e ∈ (primorial ⌊t⌋₊).divisors, (e : ℝ) ^ σ / (e.totient : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        ring

theorem range_eq_Icc (n : ℕ) : (range (n + 1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩

/-- The frozen `Cof2VrB.SmoothTail`, from `Cof2VrB.CZPoly`. -/
theorem smoothTail (hCZ : Cof2VrB.CZPoly) : Cof2VrB.SmoothTail := by
  intro hR κ J hκ0 hκ1
  obtain ⟨C1, x1, hC1, hx1⟩ := hCZ hR κ hκ0 hκ1
  obtain ⟨x2, hx2⟩ := logpow_le_exp (6 + J) κ hκ0
  refine ⟨C1 ^ 3, max (max x1 x2) (Real.exp 1), by positivity, ?_⟩
  intro x hx fa ν t r N ht2 htZ
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxone : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp 1]) hxe
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hLs : 0 < L ^ (1 - κ) := Real.rpow_pos_of_pos hL0 _
  set σ : ℝ := 1 / L ^ (1 - κ) with hσdef
  have hσ0 : 0 ≤ σ := by positivity
  have hcz := (hx1 x hx1').1
  -- Rankin
  have hT := tail_le x hxone fa ν t r N σ hσ0
  rw [sum_rpow_div] at hT
  -- E^{-σ} = exp(-L^κ/100)
  have hLk : L / L ^ (1 - κ) = L ^ κ := by
    rw [div_eq_iff hLs.ne', ← Real.rpow_add hL0, show κ + (1 - κ) = 1 by ring, Real.rpow_one]
  have hE : (x ^ (1 / 100 : ℝ)) ^ (-σ) = Real.exp (-(L ^ κ / 100)) := by
    rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 1
    rw [← hL, hσdef, ← hLk]
    ring
  -- each factor is at most (p/(p-1))^3
  have ht0 : 0 ≤ t := by linarith
  have hfac : ∀ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime,
      1 + (p : ℝ) ^ σ / ((p : ℝ) - 1) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    have hpn : p ≤ ⌊t⌋₊ := by have := (Finset.mem_filter.mp hp).1; rw [Finset.mem_range] at this; omega
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hpt : (p : ℝ) ≤ t := le_trans (Nat.cast_le.mpr hpn) (Nat.floor_le ht0)
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpZ : Real.log p ≤ L ^ (1 - κ) := by
      have := Real.log_le_log hp0 (le_trans hpt htZ)
      rwa [Real.log_exp] at this
    have hps : (p : ℝ) ^ σ ≤ 3 := by
      rw [Real.rpow_def_of_pos hp0]
      have h1 : Real.log p * σ ≤ 1 := by
        rw [hσdef, mul_one_div, div_le_one hLs]; exact hpZ
      have h2 : Real.exp (Real.log p * σ) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
      have h3 : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9; linarith
      linarith
    have hu : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    set u := 1 / ((p : ℝ) - 1) with hudef
    have hu0 : 0 < u := by positivity
    have hpu : (p : ℝ) / ((p : ℝ) - 1) = 1 + u := by rw [hudef]; field_simp; ring
    have hpsu : (p : ℝ) ^ σ / ((p : ℝ) - 1) ≤ 3 * u := by
      rw [hudef, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hps hu0.le
    rw [hpu]
    nlinarith [hu0, sq_nonneg u, pow_pos hu0 3]
  have hprod : ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) ≤
      (C1 * L ^ (2 : ℝ)) ^ 3 := by
    calc ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1))
        ≤ ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) hfac
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : (0 : ℝ) ≤ (p : ℝ) ^ σ := Real.rpow_nonneg (by linarith) _
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
      _ = (Rough.cZ t) ^ 3 := by
          rw [Finset.prod_pow, Rough.cZ, range_eq_Icc]
      _ ≤ (Rough.cZ (Rough.Zc x κ)) ^ 3 := by
          refine pow_le_pow_left₀ (cZ_nonneg t) (cZ_mono htZ) 3
      _ ≤ (C1 * L ^ (2 : ℝ)) ^ 3 := pow_le_pow_left₀ (cZ_nonneg _) hcz 3
  -- the final saving
  have hfin : L ^ (6 : ℝ) * Real.exp (-(L ^ κ / 100)) ≤ L ^ (-J) := by
    have h := hx2 x hx2'
    have hpos : 0 < L ^ (6 + J) := Real.rpow_pos_of_pos hL0 _
    rw [Real.exp_neg]
    calc L ^ (6 : ℝ) * (Real.exp (L ^ κ / 100))⁻¹ ≤ L ^ (6 : ℝ) * (L ^ (6 + J))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL0.le _)
          exact inv_anti₀ hpos h
      _ = L ^ (-J) := by
          rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]
          congr 1; ring
  have hexp0 : 0 ≤ Real.exp (-(L ^ κ / 100)) := (Real.exp_pos _).le
  calc _ ≤ (x ^ (1 / 100 : ℝ)) ^ (-σ) *
        ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) := hT
    _ = Real.exp (-(L ^ κ / 100)) *
        ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) := by rw [hE]
    _ ≤ Real.exp (-(L ^ κ / 100)) * (C1 * L ^ (2 : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left hprod hexp0
    _ = C1 ^ 3 * (L ^ (6 : ℝ) * Real.exp (-(L ^ κ / 100))) := by
        rw [mul_pow, ← Real.rpow_natCast (L ^ (2 : ℝ)) 3, ← Real.rpow_mul hL0.le]
        norm_num
        ring
    _ ≤ C1 ^ 3 * L ^ (-J) := mul_le_mul_of_nonneg_left hfin (by positivity)

end ST1109
