import ArcL2Targets

/-!
# A local proof of `ArcsAL.NonVacAL` (ArcL2, unit: check of node n21)

Construction (that of n21's report, with the threshold replaced by `Filter.atTop` conditions):
`x = exp L` for a large real `L`; `q = s0 = 3`; `χm` a non-principal character mod 3, `χk = 1`;
`p` a Bertrand prime in `(⌈exp(L/4)⌉₊, 2⌈exp(L/4)⌉₊]`, `m0 = 3p`, `M = m0/2`, `N = p/2`;
`α` the singleton `-1` at `m0` (admissible with `v = 0`, `M1 = m0 - 1`, `M2 = m0`, `g0 = 1`,
since `s(3p) = 3`, `r(3p) = p`, `μ(p) = -1`, `p > x^{1/5}`); `β` the singleton `1` at `p`;
`ℓ` a Bertrand prime in `(⌈L^Cflat⌉₊, 2⌈L^Cflat⌉₊]`, `P = ℓ`, `Pset = {ℓ}`, `w = 1`, `u = 0`.
Then the integrand is a positive constant.
-/

namespace NonVacProof765

open Filter Topology Complex ArcsAL ArcsMV

/-- The coefficient sequence with the single nonzero value `c` at `m0`. -/
noncomputable def sing (m0 : ℤ) (c : ℂ) : ℤ → ℂ := fun m => if m = m0 then c else 0

theorem sing_self (m0 : ℤ) (c : ℂ) : sing m0 c m0 = c := ite_eq_left rfl

theorem sing_ne {m0 m : ℤ} (c : ℂ) (h : m ≠ m0) : sing m0 c m = 0 := ite_eq_right h

/-- `‖n^{it}‖ = 1` for `n ≥ 1`. -/
theorem norm_cpow_tI {n : ℕ} (hn : 0 < n) (t : ℝ) : ‖(n : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

/-- A Dirichlet polynomial with one nonzero coefficient inside its range. -/
theorem dpoly_single (H : ℕ) (a : ℕ → ℂ) (n0 : ℕ) (h1 : 1 ≤ n0) (hH : n0 ≤ H)
    (ha : ∀ n, n ≠ n0 → a n = 0) (t : ℝ) :
    dpoly H a t = a n0 * (n0 : ℂ) ^ ((t : ℂ) * I) := by
  unfold dpoly
  rw [Finset.sum_eq_single n0]
  · intro b _ hb
    rw [ha b hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨h1, hH⟩) h

/-- `s(3p) = 3` when `3 ≤ Z < p`, `p` prime. -/
theorem sPart_three_mul {Z : ℝ} {p : ℕ} (hp : p.Prime) (h3 : (3 : ℝ) ≤ Z) (hZ : Z < p) :
    sPart Z (3 * p) = 3 := by
  have hp3 : p ≠ 3 := by
    intro h
    rw [h] at hZ
    norm_num at hZ
    linarith
  unfold sPart
  have hfilter : (Nat.primeFactors (3 * p)).filter (fun r : ℕ => (r : ℝ) ≤ Z) = {3} := by
    rw [Nat.primeFactors_mul (by norm_num) hp.ne_zero, Nat.prime_three.primeFactors,
      hp.primeFactors]
    ext r
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hr⟩
      · exact h
      · rw [h] at hr
        exact absurd hr (not_le.mpr hZ)
    · rintro rfl
      exact ⟨Or.inl rfl, by exact_mod_cast h3⟩
  rw [hfilter, Finset.prod_singleton]
  have h3p : ¬ (3 ∣ p) := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hfac : (3 * p).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hp.ne_zero, Finsupp.add_apply,
      Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd h3p]
  rw [hfac, pow_one]

/-- `r(3p) = p` when `3 ≤ Z < p`, `p` prime. -/
theorem rPart_three_mul {Z : ℝ} {p : ℕ} (hp : p.Prime) (h3 : (3 : ℝ) ≤ Z) (hZ : Z < p) :
    rPart Z (3 * p) = p := by
  unfold rPart
  rw [sPart_three_mul hp h3 hZ]
  exact Nat.mul_div_cancel_left p (by norm_num)

/-- The singleton `-1` at `m0` is admissible on `(m0/2, m0]` when `r(m0)` is a prime `> x^{1/5}`. -/
theorem adm_single (x κ : ℝ) (m0 r : ℕ) (hr : r.Prime) (hx : 0 ≤ x) (hm0 : 2 ≤ m0)
    (hrp : rPart (Real.exp (Real.log x ^ (1 - κ))) m0 = r) (hU : x ^ (1 / 5 : ℝ) < r) :
    Adm x κ ((m0 : ℝ) / 2) (sing (m0 : ℤ) (-1)) := by
  have hm0R : (2 : ℝ) ≤ m0 := by exact_mod_cast hm0
  refine ⟨0, (m0 : ℝ) - 1, (m0 : ℝ), fun _ => 1, by simpa using hx, by linarith, by linarith,
    by linarith, fun _ => by simp, ?_⟩
  intro m
  by_cases hm : m = (m0 : ℤ)
  · subst hm
    have hcond : (m0 : ℝ) - 1 < (((m0 : ℤ) : ℝ)) ∧ (((m0 : ℤ) : ℝ)) ≤ (m0 : ℝ) := by
      rw [Int.cast_natCast]
      exact ⟨by linarith, le_refl _⟩
    rw [ite_eq_left hcond, sing_self, Int.toNat_natCast, hrp, ArithmeticFunction.moebius_apply_prime hr,
      ite_eq_left hU]
    simp
  · have hcond : ¬ ((m0 : ℝ) - 1 < (m : ℝ) ∧ (m : ℝ) ≤ (m0 : ℝ)) := by
      rintro ⟨h1, h2⟩
      have h1' : (m0 : ℤ) - 1 < m := by
        have : ((((m0 : ℤ) - 1 : ℤ)) : ℝ) < (m : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h2' : m ≤ (m0 : ℤ) := by
        have : (m : ℝ) ≤ (((m0 : ℤ)) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    rw [ite_eq_right hcond, sing_ne _ hm]

/-- `M_α^{(3)}` of the singleton `-1` at `3p`, for `M = 3p/2`, `q = s0 = 3`. -/
theorem Mal_single (p : ℕ) (hp : 0 < p) (hcop : Nat.Coprime p 3) (χ : DirichletCharacter ℂ 3)
    (t : ℝ) :
    Mal (((3 * p : ℕ) : ℝ) / 2) 3 3 χ (sing ((3 * p : ℕ) : ℤ) (-1)) t =
      ((((3 * p : ℕ) : ℝ) / 2 : ℝ) : ℂ)⁻¹ *
        ((-1) * χ (p : ZMod 3) * ((3 * p : ℕ) : ℂ) ^ ((t : ℂ) * I)) := by
  unfold Mal
  congr 1
  have hfl : ⌊2 * (((3 * p : ℕ) : ℝ) / 2)⌋₊ = 3 * p := by
    rw [show 2 * (((3 * p : ℕ) : ℝ) / 2) = ((3 * p : ℕ) : ℝ) by ring, Nat.floor_natCast]
  rw [hfl, dpoly_single _ _ (3 * p) (by omega) le_rfl]
  · rw [Nat.mul_div_cancel_left p (by norm_num : 0 < 3), ite_eq_left ⟨dvd_mul_right 3 p, hcop⟩,
      sing_self]
  · intro n hn
    have hne : (n : ℤ) ≠ ((3 * p : ℕ) : ℤ) := fun h => hn (by exact_mod_cast h)
    rw [sing_ne _ hne, zero_mul, ite_self]

/-- `N_β` of the singleton `1` at `k0`, for `N = k0/2`. -/
theorem Nbe_single (k0 : ℕ) (hk0 : 0 < k0) (χ : DirichletCharacter ℂ 3) (t : ℝ) :
    Nbe ((k0 : ℝ) / 2) 3 χ (sing (k0 : ℤ) 1) t =
      (((k0 : ℝ) / 2 : ℝ) : ℂ)⁻¹ * (1 * χ (k0 : ZMod 3) * (k0 : ℂ) ^ ((t : ℂ) * I)) := by
  unfold Nbe
  congr 1
  have hfl : ⌊2 * ((k0 : ℝ) / 2)⌋₊ = k0 := by
    rw [show 2 * ((k0 : ℝ) / 2) = (k0 : ℝ) by ring, Nat.floor_natCast]
  rw [hfl, dpoly_single _ _ k0 hk0 le_rfl]
  · rw [sing_self]
  · intro n hn
    have hne : (n : ℤ) ≠ (k0 : ℤ) := fun h => hn (by exact_mod_cast h)
    rw [sing_ne _ hne, zero_mul]

/-- `P_s` of the single prime `ℓ` with weight `1`, for `P = ℓ`. -/
theorem Ps_single (ell : ℕ) (t : ℝ) :
    Ps (ell : ℝ) {ell} (fun _ => 1) t = ((ell : ℝ) : ℂ)⁻¹ * (1 * (ell : ℂ) ^ ((t : ℂ) * I)) := by
  unfold Ps
  rw [Finset.sum_singleton]

/-- A non-principal Dirichlet character modulo 3. -/
theorem exists_nonprincipal : ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 := by
  have h2 : (2 : ZMod 3) ≠ 1 := by decide
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod 3) ℂ h2
  refine ⟨χ, fun h => hχ ?_⟩
  rw [h]
  apply MulChar.one_apply
  have : IsUnit (((2 : ℕ) : ZMod 3)) := (ZMod.isUnit_iff_coprime 2 3).mpr (by norm_num)
  simpa using this

/-- All the size conditions on `L = log x`, eventually. -/
theorem ev_conds {Bq κ ϑ cX Cflat : ℝ} (hBq : 0 < Bq) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hϑ0 : 0 < ϑ)
    (hCflat : 1 ≤ Cflat) (x1 : ℝ) :
    ∀ᶠ L in atTop, 1 ≤ L ∧ x1 ≤ L ∧ 3 ≤ L ^ Bq ∧ 4 ≤ L ^ κ ∧ 2 ≤ L ^ (1 - κ) ∧
      2 ≤ Real.exp (L / 12) ∧ 12 / cX ≤ Real.exp (L / 2) ∧
      Real.log 4 + Cflat * Real.log L ≤ L ^ ϑ := by
  have h3 := (tendsto_rpow_atTop hBq).eventually_ge_atTop (3 : ℝ)
  have h4 := (tendsto_rpow_atTop hκ0).eventually_ge_atTop (4 : ℝ)
  have h5 := (tendsto_rpow_atTop (sub_pos.mpr hκ1)).eventually_ge_atTop (2 : ℝ)
  have h6 := (Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 12))).eventually_ge_atTop (2 : ℝ)
  have h7 := (Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually_ge_atTop (12 / cX)
  have h8 := (tendsto_rpow_atTop hϑ0).eventually_ge_atTop (2 * Real.log 4)
  have hC0 : 0 < Cflat := by linarith
  have h9 := (isLittleO_log_rpow_atTop hϑ0).def (show (0 : ℝ) < 1 / (2 * Cflat) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop x1, h3, h4, h5, h6, h7, h8, h9]
    with L hL1 hLx1 hL3 hL4 hL5 hL6 hL7 hL8 hL9
  refine ⟨hL1, hLx1, hL3, hL4, hL5, hL6, hL7, ?_⟩
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hrp : 0 ≤ L ^ ϑ := Real.rpow_nonneg (by linarith) ϑ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogL, abs_of_nonneg hrp] at hL9
  have : Cflat * Real.log L ≤ L ^ ϑ / 2 := by
    calc Cflat * Real.log L ≤ Cflat * (1 / (2 * Cflat) * L ^ ϑ) :=
          mul_le_mul_of_nonneg_left hL9 hC0.le
      _ = L ^ ϑ / 2 := by field_simp
  linarith

/-- `NonVacAL`, as frozen in `ArcL2Targets` (n12). -/
theorem nonVacAL : NonVacAL := by
  intro Bq Bt C κ ϑ cX Cflat hBq hBt hC hκ0 hκ1 hϑ0 hϑ1 hcX hCflat x1
  obtain ⟨L, hL1, hx1, hBqL, hκL, h1κ, h12, hcX2, hlog⟩ :=
    (ev_conds (cX := cX) hBq hκ0 hκ1 hϑ0 hCflat x1).exists
  have hL0 : 0 < L := by linarith
  have hlogx : Real.log (Real.exp L) = L := Real.log_exp L
  -- the prime `p`
  have he4pos : 0 < Real.exp (L / 4) := Real.exp_pos _
  have he4one : 1 ≤ Real.exp (L / 4) := Real.one_le_exp (by linarith)
  obtain ⟨p, hp, hap, hpa⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ⌈Real.exp (L / 4)⌉₊ (Nat.ceil_pos.mpr he4pos).ne'
  have hpge : Real.exp (L / 4) < p :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hap)
  have hple : (p : ℝ) ≤ 4 * Real.exp (L / 4) := by
    have h1 : (p : ℝ) ≤ 2 * (⌈Real.exp (L / 4)⌉₊ : ℝ) := by exact_mod_cast hpa
    have h2 := Nat.ceil_lt_add_one he4pos.le
    linarith
  -- `Z` and `U`
  have hZe4 : Real.exp (L ^ (1 - κ)) ≤ Real.exp (L / 4) := by
    apply Real.exp_le_exp.mpr
    rw [Real.rpow_sub hL0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hL0.le (by norm_num) hκL
  have hZ3 : (3 : ℝ) ≤ Real.exp (L ^ (1 - κ)) := by
    have := Real.add_one_le_exp (L ^ (1 - κ))
    linarith
  have hZp : Real.exp (Real.log (Real.exp L) ^ (1 - κ)) < p := by
    rw [hlogx]
    linarith
  have hZ3' : (3 : ℝ) ≤ Real.exp (Real.log (Real.exp L) ^ (1 - κ)) := by
    rw [hlogx]
    exact hZ3
  have hU : (Real.exp L) ^ (1 / 5 : ℝ) < p := by
    rw [← Real.exp_mul]
    have : Real.exp (L * (1 / 5)) ≤ Real.exp (L / 4) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h6 : (Real.exp L) ^ (1 / 6 : ℝ) ≤ (p : ℝ) / 2 := by
    rw [← Real.exp_mul]
    have hsplit : Real.exp (L / 4) = Real.exp (L * (1 / 6)) * Real.exp (L / 12) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpos := Real.exp_pos (L * (1 / 6))
    nlinarith
  have hp3 : p ≠ 3 := by
    have : (3 : ℝ) < p := lt_of_le_of_lt hZ3' hZp
    intro h
    rw [h] at this
    norm_num at this
  have hcop : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr hp3
  have hpu : IsUnit ((p : ZMod 3)) := (ZMod.isUnit_iff_coprime p 3).mpr hcop
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  -- the prime `ℓ`
  have hLC1 : 1 ≤ L ^ Cflat := Real.one_le_rpow hL1 (by linarith)
  obtain ⟨ell, hell, hbell, hellb⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ⌈L ^ Cflat⌉₊ (Nat.ceil_pos.mpr (by linarith)).ne'
  have hellge : L ^ Cflat < ell := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hbell)
  have hellle : (ell : ℝ) ≤ 4 * L ^ Cflat := by
    have h1 : (ell : ℝ) ≤ 2 * (⌈L ^ Cflat⌉₊ : ℝ) := by exact_mod_cast hellb
    have h2 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L ^ Cflat)
    linarith
  have hellpos : (0 : ℝ) < ell := by exact_mod_cast hell.pos
  have hlogell : Real.log ell ≤ L ^ ϑ := by
    calc Real.log ell ≤ Real.log (4 * L ^ Cflat) := Real.log_le_log hellpos hellle
      _ = Real.log 4 + Cflat * Real.log L := by
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL0]
      _ ≤ L ^ ϑ := hlog
  -- the character
  obtain ⟨χm, hχm⟩ := exists_nonprincipal
  have hχp : χm (p : ZMod 3) ≠ 0 := (hpu.map χm).ne_zero
  have hχ1p : (1 : DirichletCharacter ℂ 3) (p : ZMod 3) = 1 := MulChar.one_apply hpu
  -- the witnesses
  refine ⟨Real.exp L, ?_, ((3 * p : ℕ) : ℝ) / 2, (p : ℝ) / 2, (ell : ℝ), 0, 3, 3, χm, 1, {ell},
    fun _ => 1, sing ((3 * p : ℕ) : ℤ) (-1), sing (p : ℤ) 1,
    le_refl _, ?_, by norm_num, fun r hr => Nat.dvd_of_mem_primeFactors hr, hχm, ?_, h6, ?_, ?_, ?_,
    ?_, fun _ => by simp, ?_, ?_, ?_, ?_⟩
  · -- `x1 ≤ x`
    have := Real.add_one_le_exp L
    linarith
  · -- `q ≤ L^Bq`
    rw [hlogx]
    exact_mod_cast hBqL
  · -- `x^{1/6} ≤ M`
    push_cast
    linarith
  · -- `M N ≤ cX x`
    have hsq : (p : ℝ) ^ 2 ≤ 16 * Real.exp (L / 2) := by
      have : Real.exp (L / 2) = Real.exp (L / 4) * Real.exp (L / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      nlinarith
    have hexpL : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h12' : 12 ≤ cX * Real.exp (L / 2) := by
      rw [div_le_iff₀ hcX] at hcX2
      linarith
    have hE := Real.exp_pos (L / 2)
    push_cast
    rw [hexpL]
    nlinarith
  · -- `L^Cflat ≤ 2P`
    rw [hlogx]
    linarith
  · -- `log P ≤ L^ϑ`
    rw [hlogx]
    exact hlogell
  · -- `Pset` is one prime in `[P, 2P)`
    intro r hr
    rw [Finset.mem_singleton] at hr
    subst hr
    exact ⟨hell, le_refl _, by linarith⟩
  · -- `Adm`
    exact adm_single (Real.exp L) κ (3 * p) p hp (Real.exp_pos L).le (by have := hp.two_le; omega)
      (rPart_three_mul hp hZ3' hZp) hU
  · -- support of `β`
    intro k hk
    by_cases h : k = (p : ℤ)
    · subst h
      rw [Int.cast_natCast]
      constructor <;> linarith
    · exact absurd (sing_ne 1 h) hk
  · -- size of `β`
    intro k
    rw [hlogx]
    have h1C := Real.one_le_rpow hL1 hC
    by_cases h : k = (p : ℤ)
    · subst h
      rw [sing_self, norm_one]
      exact h1C
    · rw [sing_ne 1 h, norm_zero]
      linarith
  · -- the integral is positive
    have hM0 : (0 : ℝ) < ((3 * p : ℕ) : ℝ) / 2 := by
      have : (0 : ℝ) < ((3 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * p)
      linarith
    have hN0 : (0 : ℝ) < (p : ℝ) / 2 := by linarith
    have hPsN : ∀ t : ℝ, ‖Ps (ell : ℝ) {ell} (fun _ => 1) t‖ = ‖((ell : ℝ) : ℂ)⁻¹‖ := by
      intro t
      rw [Ps_single, norm_mul, norm_mul, norm_one, norm_cpow_tI hell.pos, one_mul, mul_one]
    have hMalN : ∀ t : ℝ, ‖Mal (((3 * p : ℕ) : ℝ) / 2) 3 3 χm (sing ((3 * p : ℕ) : ℤ) (-1)) t‖ =
        ‖((((3 * p : ℕ) : ℝ) / 2 : ℝ) : ℂ)⁻¹‖ * ‖(-1 : ℂ) * χm (p : ZMod 3)‖ := by
      intro t
      rw [Mal_single p hp.pos hcop, norm_mul, norm_mul, norm_cpow_tI (by omega), mul_one]
    have hNbeN : ∀ t : ℝ, ‖Nbe ((p : ℝ) / 2) 3 1 (sing (p : ℤ) 1) t‖ =
        ‖(((p : ℝ) / 2 : ℝ) : ℂ)⁻¹‖ * ‖(1 : ℂ) * (1 : DirichletCharacter ℂ 3) (p : ZMod 3)‖ := by
      intro t
      rw [Nbe_single p hp.pos, norm_mul, norm_mul, norm_cpow_tI hp.pos, mul_one]
    have hA : 0 < ‖((ell : ℝ) : ℂ)⁻¹‖ :=
      norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hellpos.ne'))
    have hB : 0 < ‖((((3 * p : ℕ) : ℝ) / 2 : ℝ) : ℂ)⁻¹‖ * ‖(-1 : ℂ) * χm (p : ZMod 3)‖ :=
      mul_pos (norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM0.ne')))
        (norm_pos_iff.mpr (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hχp))
    have hC' : 0 < ‖(((p : ℝ) / 2 : ℝ) : ℂ)⁻¹‖ *
        ‖(1 : ℂ) * (1 : DirichletCharacter ℂ 3) (p : ZMod 3)‖ := by
      refine mul_pos (norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hN0.ne')))
        (norm_pos_iff.mpr ?_)
      rw [hχ1p, mul_one]
      exact one_ne_zero
    simp only [hPsN, hMalN, hNbeN]
    rw [intervalIntegral.integral_const, smul_eq_mul, hlogx]
    have hT : 0 < ((3 * p : ℕ) : ℝ) / 2 * ((p : ℝ) / 2) * L ^ Bt :=
      mul_pos (mul_pos hM0 hN0) (Real.rpow_pos_of_pos hL0 _)
    apply mul_pos
    · linarith
    · exact mul_pos (mul_pos (pow_pos hA 2) (pow_pos hB 2)) (pow_pos hC' 2)

end NonVacProof765
