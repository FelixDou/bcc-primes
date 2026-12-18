import FoldNVBScale811
-- unit: NVB783Main.lean (sha256 1cc7c237362ce42a...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace NVBFold811 (was NVB783); proofs unchanged apart from names.

/-!
# NonVacB (ArcRed), module 3: the instance, and `ArcsFold.ArcsMJ.NonVacB`.

Construction, for given `Bq, Bt, Bm, C, cX > 0` (`C ≥ 0`), `C_♭ ≥ 1` and `x1`: a natural `t` with
`t ≥ 10^30`, `t ≥ 30 C_♭` and `L = (t^2)^10` large in terms of `Bq, cX, x1` (`Filter.atTop`); `x = e^L`.
* The bands, `J = t^2`, `w_i` of module 2 (from H613 of Headline); `RootHyp` at `C_♭`.
* One tuple `a` (one prime of each band, all bands nonempty since `V_i ≥ 1/32`), `A = aval a`,
 `Y = A/2` (so `A/Y = 2` and `etaNV(A/Y) > 0`); `k = (Y, 1, etaNV, psiNV, cmpM1 L 2 Y)`.
* `ρ(p) = 1` if `p ∣ A`, else `0`: it kills every tuple but `a` (disjoint bands), so `‖Bl(t)‖` is constant.
* `q = s0 = 3`, `χm` non-principal mod 3, `χk = 1`; `p` a Bertrand prime in `(⌈e^{L/4}⌉, 2⌈e^{L/4}⌉]`;
 `M = 3p/2`, `α` the singleton `-1` at `3p` (admissible: `s(3p) = 3`, `r(3p) = p > x^{1/5}`, `μ(p) = -1`);
 `N = p/2`, `β` the singleton `1` at `p` (`p > Z`, so `Z`-sifted); `μ = 1`.
Then the integrand is a positive constant, and the integral over `[-T, T]`, `T = MN L^{Bt} > 0`, is positive.
The analytic lemmas are adapted from the closed NonVacProof765 (ArcL2, n12).
-/

namespace NVBFold811

open Filter Topology Reg ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot NVB783 ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ

set_option maxHeartbeats 800000

/-- The coefficient sequence with the single nonzero value `c` at `m0`. -/
noncomputable def oneAt (m0 : ℤ) (c : ℂ) : ℤ → ℂ := fun m => if m = m0 then c else 0

lemma oneAt_self (m0 : ℤ) (c : ℂ) : oneAt m0 c m0 = c := if_pos rfl

lemma oneAt_ne {m0 m : ℤ} (c : ℂ) (h : m ≠ m0) : oneAt m0 c m = 0 := if_neg h

/-- `ρ(p) = 1` on the divisors of `A`, `0` elsewhere. -/
noncomputable def rhoAt (A : ℕ) : ℕ → ℂ := fun p => if p ∣ A then 1 else 0

lemma rhoAt_apply (A p : ℕ) : rhoAt A p = if p ∣ A then 1 else 0 := rfl

/-- `‖n^{it}‖ = 1` for `n ≥ 1`. -/
lemma norm_natCast_cpow_tI {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

/-- `‖e(r)‖ = 1`. -/
lemma norm_exp_2piI (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- A Dirichlet polynomial with one nonzero coefficient inside its range. -/
lemma dpoly_one (H : ℕ) (a : ℕ → ℂ) (n0 : ℕ) (h1 : 1 ≤ n0) (hH : n0 ≤ H)
    (ha : ∀ n, n ≠ n0 → a n = 0) (t : ℝ) :
    dpoly H a t = a n0 * (n0 : ℂ) ^ ((t : ℂ) * Complex.I) := by
  unfold dpoly
  rw [Finset.sum_eq_single n0]
  · intro b _ hb
    rw [ha b hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨h1, hH⟩) h

/-- `s(3p) = 3` when `3 ≤ Z < p`, `p` prime. -/
lemma sPart_3p {Z : ℝ} {p : ℕ} (hp : p.Prime) (h3 : (3 : ℝ) ≤ Z) (hZ : Z < p) :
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
lemma rPart_3p {Z : ℝ} {p : ℕ} (hp : p.Prime) (h3 : (3 : ℝ) ≤ Z) (hZ : Z < p) :
    rPart Z (3 * p) = p := by
  unfold rPart
  rw [sPart_3p hp h3 hZ]
  exact Nat.mul_div_cancel_left p (by norm_num)

/-- The singleton `-1` at `m0` is admissible on `(m0/2, m0]` when `r(m0)` is a prime `> x^{1/5}`. -/
lemma adm_oneAt (x κ : ℝ) (m0 r : ℕ) (hr : r.Prime) (hx : 0 ≤ x) (hm0 : 2 ≤ m0)
    (hrp : rPart (Real.exp (Real.log x ^ (1 - κ))) m0 = r) (hU : x ^ (1 / 5 : ℝ) < r) :
    Adm x κ ((m0 : ℝ) / 2) (oneAt (m0 : ℤ) (-1)) := by
  have hm0R : (2 : ℝ) ≤ m0 := by exact_mod_cast hm0
  refine ⟨0, (m0 : ℝ) - 1, (m0 : ℝ), fun _ => 1, by simpa using hx, by linarith, by linarith,
    by linarith, fun _ => by simp, ?_⟩
  intro m
  by_cases hm : m = (m0 : ℤ)
  · subst hm
    have hcond : (m0 : ℝ) - 1 < (((m0 : ℤ) : ℝ)) ∧ (((m0 : ℤ) : ℝ)) ≤ (m0 : ℝ) := by
      rw [Int.cast_natCast]
      exact ⟨by linarith, le_refl _⟩
    rw [if_pos hcond, oneAt_self, Int.toNat_natCast, hrp, ArithmeticFunction.moebius_apply_prime hr,
      if_pos hU]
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
    rw [if_neg hcond, oneAt_ne _ hm]

/-- `M_α^{(3)}` of the singleton `-1` at `3p`, for `M = 3p/2`, `q = s0 = 3`. -/
lemma Mal_oneAt (p : ℕ) (hp : 0 < p) (hcop : Nat.Coprime p 3) (χ : DirichletCharacter ℂ 3)
    (t : ℝ) :
    Mal (((3 * p : ℕ) : ℝ) / 2) 3 3 χ (oneAt ((3 * p : ℕ) : ℤ) (-1)) t =
      ((((3 * p : ℕ) : ℝ) / 2 : ℝ) : ℂ)⁻¹ *
        ((-1) * χ (p : ZMod 3) * ((3 * p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) := by
  unfold Mal
  congr 1
  have hfl : ⌊2 * (((3 * p : ℕ) : ℝ) / 2)⌋₊ = 3 * p := by
    rw [show 2 * (((3 * p : ℕ) : ℝ) / 2) = ((3 * p : ℕ) : ℝ) by ring, Nat.floor_natCast]
  rw [hfl, dpoly_one _ _ (3 * p) (by omega) le_rfl]
  · rw [Nat.mul_div_cancel_left p (by norm_num : 0 < 3), if_pos ⟨dvd_mul_right 3 p, hcop⟩,
      oneAt_self]
  · intro n hn
    have hne : (n : ℤ) ≠ ((3 * p : ℕ) : ℤ) := fun h => hn (by exact_mod_cast h)
    rw [oneAt_ne _ hne, zero_mul, ite_self]

/-- `N_β` of the singleton `1` at `k0`, for `N = k0/2`. -/
lemma Nbe_oneAt (k0 : ℕ) (hk0 : 0 < k0) (χ : DirichletCharacter ℂ 3) (t : ℝ) :
    Nbe ((k0 : ℝ) / 2) 3 χ (oneAt (k0 : ℤ) 1) t =
      (((k0 : ℝ) / 2 : ℝ) : ℂ)⁻¹ * (1 * χ (k0 : ZMod 3) * (k0 : ℂ) ^ ((t : ℂ) * Complex.I)) := by
  unfold Nbe
  congr 1
  have hfl : ⌊2 * ((k0 : ℝ) / 2)⌋₊ = k0 := by
    rw [show 2 * ((k0 : ℝ) / 2) = (k0 : ℝ) by ring, Nat.floor_natCast]
  rw [hfl, dpoly_one _ _ k0 hk0 le_rfl]
  · rw [oneAt_self]
  · intro n hn
    have hne : (n : ℤ) ≠ (k0 : ℤ) := fun h => hn (by exact_mod_cast h)
    rw [oneAt_ne _ hne, zero_mul]

/-- A non-principal Dirichlet character modulo 3. -/
lemma exists_nonprincipal3 : ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 := by
  have h2 : (2 : ZMod 3) ≠ 1 := by decide
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod 3) ℂ h2
  refine ⟨χ, fun h => hχ ?_⟩
  rw [h]
  apply MulChar.one_apply
  have : IsUnit (((2 : ℕ) : ZMod 3)) := (ZMod.isUnit_iff_coprime 2 3).mpr (by norm_num)
  simpa using this

/-- `Bl` when the coefficient `ρ` kills every tuple but `a`. -/
lemma Bl_one (X : Data) (a : Tup X) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ)
    (h1 : sig ρ (aval a) = 1) (h0 : ∀ b : Tup X, b ≠ a → sig ρ (aval b) = 0) (t : ℝ) :
    Bl X Y η μ ρ t = ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
      (((η ((aval a : ℝ) / Y) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval a : ℝ) / Y : ℝ) : ℂ)) *
        ((aval a : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) := by
  unfold Bl
  rw [Finset.sum_eq_single a]
  · rw [h1, one_mul]
  · intro b _ hb
    rw [h0 b hb, zero_mul, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

lemma t_le_vl (t : ℕ) : (t : ℝ) ≤ vl t := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    simp [vl]
  · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast h
    have hM : ((t^2 : ℕ) : ℝ) = (t : ℝ)^2 := Nat.cast_pow t 2
    have hM1 : (1 : ℝ) ≤ (t : ℝ)^2 := one_le_pow₀ h1
    have h2 : (t : ℝ) ≤ (t : ℝ)^2 := by nlinarith
    calc (t : ℝ) ≤ (t : ℝ)^2 := h2
      _ ≤ ((t : ℝ)^2)^10 := le_self_pow₀ hM1 (by norm_num)
      _ = vl t := by rw [vl, hM]

lemma vl_tendsto : Tendsto vl atTop atTop :=
  tendsto_atTop_mono t_le_vl tendsto_natCast_atTop_atTop

/-- The size conditions on `L`, eventually. -/
lemma ev_L {Bq : ℝ} (hBq : 0 < Bq) (cX x1 : ℝ) :
    ∀ᶠ L in atTop, 1 ≤ L ∧ x1 ≤ L ∧ 3 ≤ L ^ Bq ∧ 4 ≤ L ^ (1 / 10 : ℝ) ∧
      2 ≤ L ^ (1 - (1 / 10 : ℝ)) ∧ 2 ≤ Real.exp (L / 12) ∧ 12 / cX ≤ Real.exp (L / 2) := by
  have h3 := (tendsto_rpow_atTop hBq).eventually_ge_atTop (3 : ℝ)
  have h4 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (4 : ℝ)
  have h5 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 10)).eventually_ge_atTop (2 : ℝ)
  have h6 := (Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 12))).eventually_ge_atTop (2 : ℝ)
  have h7 := (Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually_ge_atTop (12 / cX)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop x1, h3, h4, h5, h6, h7]
    with L hL1 hLx1 hL3 hL4 hL5 hL6 hL7
  exact ⟨hL1, hLx1, hL3, hL4, hL5, hL6, hL7⟩

set_option maxHeartbeats 4000000 in
/-- `NonVacB`, as frozen in `ArcRedTargets`. -/
theorem nonVacB : ArcsFold.ArcsMJ.NonVacB := by
  intro Bq Bt Bm C cX Cflat hBq hBt hBm hC hcX hCflat x1
  have ht := (eventually_ge_atTop (10^30 : ℕ)).and
    ((tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).eventually_ge_atTop
      (30 * Cflat))
  obtain ⟨t, ⟨ht30, htC⟩, hL1, hx1, hBqL, h10, h910, h12, hcX2⟩ :=
    (ht.and (vl_tendsto.eventually (ev_L hBq cX x1))).exists
  have h2t : 2 ≤ t := le_trans (by norm_num) ht30
  have ht1 : 1 ≤ t := le_trans (by norm_num) h2t
  obtain ⟨hL2, -, -, hwup, hsum, -, -⟩ := scale_bounds t ht30
  have hL0 : 0 < vl t := by linarith
  -- one tuple
  have hne : ∀ i : Fin (data t).K, (P (data t) i).Nonempty := by
    intro i
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hv := data_vb t h2t i
    rw [Vb, h, Finset.sum_empty] at hv
    norm_num at hv
  obtain ⟨a⟩ : Nonempty (Tup (data t)) := ⟨fun i => ⟨(hne i).choose, (hne i).choose_spec⟩⟩
  have hprime : ∀ i : Fin (data t).K, ((a i).1).Prime := fun i => data_prime t i _ (a i).property
  have hApos : 0 < aval a := Finset.prod_pos (fun i _ => (hprime i).pos)
  have hAR : (0 : ℝ) < (aval a : ℝ) := by exact_mod_cast hApos
  have hAupper : (aval a : ℝ) ≤ Real.exp (2 * ∑ i, vw t i) := by
    unfold aval
    push_cast
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact data_band_upper t i _ (a i).property
  have h01 : (0 : Fin 21) ≠ 1 := by decide
  have hd0 : (a (0 : Fin 21)).1 ∣ aval a := by
    unfold aval
    exact Finset.dvd_prod_of_mem (fun i => (a i).1) (Finset.mem_univ _)
  have hd1 : (a (1 : Fin 21)).1 ∣ aval a := by
    unfold aval
    exact Finset.dvd_prod_of_mem (fun i => (a i).1) (Finset.mem_univ _)
  have hne01 : (a (0 : Fin 21)).1 ≠ (a (1 : Fin 21)).1 :=
    data_distinct t (0 : Fin 21) (1 : Fin 21) h01 _ _ (a (0 : Fin 21)).property
      (a (1 : Fin 21)).property
  have hcop01 : Nat.Coprime (a (0 : Fin 21)).1 (a (1 : Fin 21)).1 :=
    (Nat.coprime_primes (hprime (0 : Fin 21)) (hprime (1 : Fin 21))).mpr hne01
  have h2a : 2 * (a (0 : Fin 21)).1 ≤ aval a := by
    have hle := Nat.le_of_dvd hApos (hcop01.mul_dvd_of_dvd_of_dvd hd0 hd1)
    have h2 := (hprime (1 : Fin 21)).two_le
    calc 2 * (a (0 : Fin 21)).1 ≤ (a (1 : Fin 21)).1 * (a (0 : Fin 21)).1 :=
          Nat.mul_le_mul_right _ h2
      _ = (a (0 : Fin 21)).1 * (a (1 : Fin 21)).1 := Nat.mul_comm _ _
      _ ≤ aval a := hle
  have h2aR : 2 * ((a (0 : Fin 21)).1 : ℝ) ≤ (aval a : ℝ) := by exact_mod_cast h2a
  have hlo0 : Real.exp (vw t 0) < ((a (0 : Fin 21)).1 : ℝ) :=
    data_band_lower t (0 : Fin 21) _ (a (0 : Fin 21)).property
  have h16 := vw_lower t h2t 0
  have he16 : (2 : ℝ) ≤ Real.exp (vw t 0) := by
    have := Real.add_one_le_exp (vw t 0)
    linarith
  -- the scale `Y = A/2` and the kernel data
  let Y : ℝ := (aval a : ℝ) / 2
  have hYpos : 0 < Y := div_pos hAR (by norm_num)
  have hY1 : 1 ≤ Y := by
    show 1 ≤ (aval a : ℝ) / 2
    linarith
  have hBF : Real.exp (vw t 0) ≤ 1 * Y := by
    show Real.exp (vw t 0) ≤ 1 * ((aval a : ℝ) / 2)
    linarith
  have hlogY : Real.log Y ≤ 1 * vl t ^ (3 / 10 : ℝ) := by
    rw [one_mul, Real.log_le_iff_le_exp hYpos]
    have hYA : Y ≤ (aval a : ℝ) := by
      show (aval a : ℝ) / 2 ≤ (aval a : ℝ)
      linarith
    exact hYA.trans (hAupper.trans (Real.exp_le_exp.mpr hsum))
  let k : Kern := ⟨Y, 1, ArcsFold.ArcsMJ.etaNV, ArcsFold.ArcsMJ.psiNV, cmpM1 (vl t) 2 Y⟩
  have hroot : RootHyp 21 (by norm_num) 2 (1 / 10) (3 / 10) 2 Cflat 1 1 1 (vl t) ArcsFold.ArcsMJ.psiNV
      (data t) rfl k := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hwup, ?_, rfl, eta_bound, eta_zero, rfl⟩
    · intro i
      rfl
    · exact vw_spacing t
    · intro i
      exact cflat_lower t Cflat (by linarith) ht1 htC i
    · change ((t^2 : ℕ) : ℝ) ≤ vl t ^ (1 / 10 : ℝ)
      rw [vl_root]
    · exact hY1
    · change Real.exp (vw t 0) ≤ 1 * Y
      exact hBF
    · exact hlogY
  -- the coefficient `ρ`
  have hsig1 : sig (rhoAt (aval a)) (aval a) = 1 := by
    unfold sig
    apply Finset.prod_eq_one
    intro r hr
    rw [rhoAt_apply, if_pos (Nat.dvd_of_mem_primeFactors hr)]
  have hsig0 : ∀ b : Tup (data t), b ≠ a → sig (rhoAt (aval a)) (aval b) = 0 := by
    intro b hb
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
      by_contra h
      push_neg at h
      exact hb (funext h)
    have hpb := data_prime t i _ (b i).property
    have hbpos : 0 < aval b := Finset.prod_pos (fun j _ => (data_prime t j _ (b j).property).pos)
    have hmem : (b i).1 ∈ (aval b).primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hpb, ?_, hbpos.ne'⟩
      unfold aval
      exact Finset.dvd_prod_of_mem (fun j => (b j).1) (Finset.mem_univ i)
    have hndvd : ¬ (b i).1 ∣ aval a := by
      intro hdvd
      have hdvd' : (b i).1 ∣ ∏ j, (a j).1 := hdvd
      obtain ⟨j, _, hj⟩ := (Prime.dvd_finset_prod_iff hpb.prime (fun j => (a j).1)).mp hdvd'
      have heq : (b i).1 = (a j).1 := (Nat.prime_dvd_prime_iff_eq hpb (hprime j)).mp hj
      by_cases hij : i = j
      · subst hij
        exact hi (Subtype.ext heq)
      · exact data_distinct t i j hij _ _ (b i).property (a j).property heq
    unfold sig
    apply Finset.prod_eq_zero hmem
    rw [rhoAt_apply, if_neg hndvd]
  have hrho : ∀ r : ℕ, ‖rhoAt (aval a) r‖ ≤ 1 := by
    intro r
    rw [rhoAt_apply]
    split_ifs <;> simp
  -- the prime `p`
  have he4pos : 0 < Real.exp (vl t / 4) := Real.exp_pos _
  have he4one : 1 ≤ Real.exp (vl t / 4) := Real.one_le_exp (by linarith)
  obtain ⟨p, hp, hap, hpa⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ⌈Real.exp (vl t / 4)⌉₊ (Nat.ceil_pos.mpr he4pos).ne'
  have hpge : Real.exp (vl t / 4) < p :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hap)
  have hple : (p : ℝ) ≤ 4 * Real.exp (vl t / 4) := by
    have h1 : (p : ℝ) ≤ 2 * (⌈Real.exp (vl t / 4)⌉₊ : ℝ) := by exact_mod_cast hpa
    have h2 := Nat.ceil_lt_add_one he4pos.le
    linarith
  have hZe4 : Real.exp (vl t ^ (1 - (1 / 10 : ℝ))) ≤ Real.exp (vl t / 4) := by
    apply Real.exp_le_exp.mpr
    rw [Real.rpow_sub hL0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hL0.le (by norm_num) h10
  have hZ3 : (3 : ℝ) ≤ Real.exp (vl t ^ (1 - (1 / 10 : ℝ))) := by
    have := Real.add_one_le_exp (vl t ^ (1 - (1 / 10 : ℝ)))
    linarith
  have hZp : Real.exp (vl t ^ (1 - (1 / 10 : ℝ))) < p := lt_of_le_of_lt hZe4 hpge
  have hU : (Real.exp (vl t)) ^ (1 / 5 : ℝ) < p := by
    rw [← Real.exp_mul]
    have : Real.exp (vl t * (1 / 5)) ≤ Real.exp (vl t / 4) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h6 : (Real.exp (vl t)) ^ (1 / 6 : ℝ) ≤ (p : ℝ) / 2 := by
    rw [← Real.exp_mul]
    have hsplit : Real.exp (vl t / 4) = Real.exp (vl t * (1 / 6)) * Real.exp (vl t / 12) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpos := Real.exp_pos (vl t * (1 / 6))
    have hmul : Real.exp (vl t * (1 / 6)) * 2 ≤ Real.exp (vl t * (1 / 6)) * Real.exp (vl t / 12) :=
      mul_le_mul_of_nonneg_left h12 hpos.le
    linarith
  have hp3 : p ≠ 3 := by
    have : (3 : ℝ) < p := lt_of_le_of_lt hZ3 hZp
    intro h
    rw [h] at this
    norm_num at this
  have hcop : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr hp3
  have hpu : IsUnit ((p : ZMod 3)) := (ZMod.isUnit_iff_coprime p 3).mpr hcop
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨χm, hχm⟩ := exists_nonprincipal3
  have hχp : χm (p : ZMod 3) ≠ 0 := (hpu.map χm).ne_zero
  have hχ1p : (1 : DirichletCharacter ℂ 3) (p : ZMod 3) = 1 := MulChar.one_apply hpu
  -- the witnesses
  refine ⟨Real.exp (vl t), ?_, ?_⟩
  · have := Real.add_one_le_exp (vl t)
    linarith
  rw [Real.log_exp]
  refine ⟨data t, rfl, k, ((3 * p : ℕ) : ℝ) / 2, (p : ℝ) / 2, 1, 3, 3, χm, 1, rhoAt (aval a),
    oneAt ((3 * p : ℕ) : ℤ) (-1), oneAt (p : ℤ) 1, hroot, rfl, ?_, fun i => data_vb t h2t i,
    le_refl _, ?_, by norm_num, fun r hr => Nat.dvd_of_mem_primeFactors hr, hχm, ?_, h6, ?_,
    one_ne_zero, ?_, hrho, ?_, ?_, ?_, ?_⟩
  · -- `J = ⌊L^{1/10}⌋`
    rw [vl_root]
    exact (Nat.floor_natCast (t^2)).symm
  · -- `q ≤ L^Bq`
    exact_mod_cast hBqL
  · -- `x^{1/6} ≤ M`
    push_cast
    linarith
  · -- `M N ≤ cX x`
    have hsq : (p : ℝ) ^ 2 ≤ 16 * Real.exp (vl t / 2) := by
      have h2 : Real.exp (vl t / 2) = Real.exp (vl t / 4) * Real.exp (vl t / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (p : ℝ) ^ 2 = (p : ℝ) * p := sq _
        _ ≤ (4 * Real.exp (vl t / 4)) * (4 * Real.exp (vl t / 4)) :=
            mul_le_mul hple hple hppos.le (by positivity)
        _ = 16 * Real.exp (vl t / 2) := by rw [h2]; ring
    have hexpL : Real.exp (vl t) = Real.exp (vl t / 2) * Real.exp (vl t / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h12' : 12 ≤ cX * Real.exp (vl t / 2) := by
      rw [div_le_iff₀ hcX] at hcX2
      linarith
    have hE := Real.exp_pos (vl t / 2)
    have hstep : (12 : ℝ) * Real.exp (vl t / 2) ≤ cX * Real.exp (vl t / 2) * Real.exp (vl t / 2) :=
      mul_le_mul_of_nonneg_right h12' hE.le
    calc ((3 * p : ℕ) : ℝ) / 2 * ((p : ℝ) / 2) = 3 / 4 * (p : ℝ) ^ 2 := by push_cast; ring
      _ ≤ 3 / 4 * (16 * Real.exp (vl t / 2)) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 12 * Real.exp (vl t / 2) := by ring
      _ ≤ cX * Real.exp (vl t / 2) * Real.exp (vl t / 2) := hstep
      _ = cX * Real.exp (vl t) := by rw [hexpL]; ring
  · -- `|μ| ≤ L^Bm`
    rw [abs_one]
    exact Real.one_le_rpow hL1 hBm.le
  · -- `Adm`
    refine adm_oneAt (Real.exp (vl t)) (1 / 10) (3 * p) p hp (Real.exp_pos _).le
      (by have := hp.two_le; omega) ?_ hU
    rw [Real.log_exp]
    exact rPart_3p hp hZ3 hZp
  · -- support of `β`, `Z`-sifted
    intro n hn
    by_cases h : n = (p : ℤ)
    · subst h
      rw [Int.cast_natCast]
      refine ⟨by linarith, by linarith, ?_⟩
      intro r hr hrZ hdvd
      have hdvd' : r ∣ p := Int.natCast_dvd_natCast.mp hdvd
      rcases Nat.Prime.eq_one_or_self_of_dvd hp r hdvd' with h1 | h1
      · exact absurd h1 hr.one_lt.ne'
      · rw [h1] at hrZ
        linarith
    · exact absurd (oneAt_ne 1 h) hn
  · -- size of `β`
    intro n
    have h1C := Real.one_le_rpow hL1 hC
    by_cases h : n = (p : ℤ)
    · subst h
      rw [oneAt_self, norm_one]
      exact h1C
    · rw [oneAt_ne 1 h, norm_zero]
      linarith
  · -- the integral is positive
    have hM0 : (0 : ℝ) < ((3 * p : ℕ) : ℝ) / 2 := by
      have : (0 : ℝ) < ((3 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * p)
      linarith
    have hN0 : (0 : ℝ) < (p : ℝ) / 2 := by linarith
    have hBlN : ∀ s : ℝ, ‖Bl (data t) k.Y ArcsFold.ArcsMJ.etaNV 1 (rhoAt (aval a)) s‖ =
        ‖((∏ i : Fin (data t).K, Vb (data t) i : ℝ) : ℂ)⁻¹‖ * ‖((k.Y : ℂ))⁻¹‖ *
          ‖((ArcsFold.ArcsMJ.etaNV ((aval a : ℝ) / k.Y) : ℝ) : ℂ)‖ := by
      intro s
      rw [Bl_one (data t) a k.Y ArcsFold.ArcsMJ.etaNV 1 (rhoAt (aval a)) hsig1 hsig0 s]
      simp only [norm_mul, norm_exp_2piI, norm_natCast_cpow_tI hApos, mul_one]
    have hMalN : ∀ s : ℝ,
        ‖Mal (((3 * p : ℕ) : ℝ) / 2) 3 3 χm (oneAt ((3 * p : ℕ) : ℤ) (-1)) s‖ =
          ‖((((3 * p : ℕ) : ℝ) / 2 : ℝ) : ℂ)⁻¹‖ * ‖(-1 : ℂ) * χm (p : ZMod 3)‖ := by
      intro s
      rw [Mal_oneAt p hp.pos hcop, norm_mul, norm_mul, norm_natCast_cpow_tI (by omega), mul_one]
    have hNbeN : ∀ s : ℝ, ‖Nbe ((p : ℝ) / 2) 3 1 (oneAt (p : ℤ) 1) s‖ =
        ‖(((p : ℝ) / 2 : ℝ) : ℂ)⁻¹‖ * ‖(1 : ℂ) * (1 : DirichletCharacter ℂ 3) (p : ZMod 3)‖ := by
      intro s
      rw [Nbe_oneAt p hp.pos, norm_mul, norm_mul, norm_natCast_cpow_tI hp.pos, mul_one]
    have hVpos : (0 : ℝ) < ∏ i : Fin (data t).K, Vb (data t) i :=
      Finset.prod_pos (fun i _ => lt_of_lt_of_le (by norm_num) (data_vb t h2t i))
    have hAY : (aval a : ℝ) / k.Y = 2 := by
      show (aval a : ℝ) / ((aval a : ℝ) / 2) = 2
      have : (aval a : ℝ) ≠ 0 := hAR.ne'
      field_simp
    have hcB : 0 < ‖((∏ i : Fin (data t).K, Vb (data t) i : ℝ) : ℂ)⁻¹‖ * ‖((k.Y : ℂ))⁻¹‖ *
        ‖((ArcsFold.ArcsMJ.etaNV ((aval a : ℝ) / k.Y) : ℝ) : ℂ)‖ := by
      rw [hAY]
      refine mul_pos (mul_pos ?_ ?_) ?_
      · exact norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hVpos.ne'))
      · exact norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hYpos.ne'))
      · exact norm_pos_iff.mpr
          (Complex.ofReal_ne_zero.mpr (eta_pos 2 (by norm_num) (by norm_num)).ne')
    have hcM : 0 < ‖((((3 * p : ℕ) : ℝ) / 2 : ℝ) : ℂ)⁻¹‖ * ‖(-1 : ℂ) * χm (p : ZMod 3)‖ :=
      mul_pos (norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM0.ne')))
        (norm_pos_iff.mpr (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hχp))
    have hcN : 0 < ‖(((p : ℝ) / 2 : ℝ) : ℂ)⁻¹‖ *
        ‖(1 : ℂ) * (1 : DirichletCharacter ℂ 3) (p : ZMod 3)‖ := by
      refine mul_pos (norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hN0.ne')))
        (norm_pos_iff.mpr ?_)
      rw [hχ1p, mul_one]
      exact one_ne_zero
    simp only [hBlN, hMalN, hNbeN]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hT : 0 < ((3 * p : ℕ) : ℝ) / 2 * ((p : ℝ) / 2) * vl t ^ Bt :=
      mul_pos (mul_pos hM0 hN0) (Real.rpow_pos_of_pos hL0 _)
    apply mul_pos
    · linarith
    · exact mul_pos (mul_pos (pow_pos hcB 2) (pow_pos hcM 2)) (pow_pos hcN 2)

end NVBFold811
