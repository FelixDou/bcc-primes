import EngLiveStmt853

/-!
# EngLive (Engine, unit; the paper lines 829-835): local proof, fresh namespace.

Instance, for given `K0, c, κ, θ, C, cX, C_♭` and `x` large, `L = log x`:
* `w_i = (8c)^i C_♭ log L` (`i = 0, ..., K0-1`; the paper's `(8c)^{i-1}` with `i` from `1`). Band `i` is
 defined as the right side of the band equation of `EngineBody`, so that equation holds by `rfl`.
* `J = 0`, `ρ = 0`, `Zz = {e1}`, `W = (0,1)`: these fields occur in no hypothesis of `EngineBody` and not in
 `EngSum`.
* `M = x^{1/2}`, `N = x^{1/3}`, `γ = 1`, `ξ = 1`.
* `α` = the indicator of a Bertrand prime `p ∈ (M, 2M]`. It is admissible with `v = 0`,
 `M1 = max(M, p-1)`, `M2 = p`, `g0 = -1`: `s(p) = 1`, `r(p) = p > U = x^{1/5}`, `μ(p) = -1`.
* `β` = the indicator of a Bertrand prime `q ∈ (N, 2N]`, and `q > N > Z = exp(L^{1-κ})`.
* Every band has a prime (Bertrand in `(e^{w_i}, 2e^{w_i}]`, as `w_i ≥ 1` and `c ≥ 2`).
"Large x" is: `x ≥ 1`, `log x ≥ e`, `c(8c)^{K0} C_♭ log L ≤ L^θ`, `x^{1/6} ≥ 1/cX`, `L^κ > 3`.
-/

namespace EngLive853

open Filter Topology Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex

/-- One position `e1`, at `ρ = 0`. -/
def onePos : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]

/-- Its companion `(0, 1)`, of determinant one. -/
def oneComp : Count.CompanionChoice onePos where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det, Count.e1]

/-- `w_i = (8c)^i C_♭ log log x`. -/
noncomputable def wv (c Cflat x : ℝ) (i : ℕ) : ℝ := (8 * c) ^ i * Cflat * Real.log (Real.log x)

/-- The data: `K0` bands, band `i` the primes of `(e^{w_i}, e^{c w_i}]`. -/
noncomputable def dat (K0 : ℕ) (c Cflat x : ℝ) : Data where
  K := K0
  J := 0
  band := fun i => (Finset.range (⌊Real.exp (c * wv c Cflat x i)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (wv c Cflat x i) < (p : ℝ))
  w := fun i => wv c Cflat x i
  ρ := 0
  Zz := onePos
  W := oneComp

/-- The indicator of the integer `p`. -/
noncomputable def ind (p : ℤ) : ℤ → ℂ := fun m => if m = p then 1 else 0

lemma ind_self (p : ℤ) : ind p p = 1 := ite_eq_left rfl

lemma ind_ne {p m : ℤ} (h : m ≠ p) : ind p m = 0 := ite_eq_right h

lemma norm_ind_le (p m : ℤ) : ‖ind p m‖ ≤ 1 := by
  unfold ind
  split_ifs <;> simp

/-- Bertrand's postulate for a real `M ≥ 1`: a prime in `(M, 2M]`. -/
lemma exists_prime_real (M : ℝ) (hM : 1 ≤ M) : ∃ p : ℕ, p.Prime ∧ M < p ∧ (p : ℝ) ≤ 2 * M := by
  have h0 : ⌊M⌋₊ ≠ 0 := (Nat.floor_pos.mpr hM).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊M⌋₊ h0
  refine ⟨p, hp, ?_, ?_⟩
  · have h1 : M < ⌊M⌋₊ + 1 := Nat.lt_floor_add_one M
    have h2 : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hlt
    push_cast at h2
    linarith
  · have h1 : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (by linarith)
    have h2 : (p : ℝ) ≤ ((2 * ⌊M⌋₊ : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at h2
    linarith

/-- `s(p) = 1` for a prime `p > Z`. -/
lemma sPart_prime {Z : ℝ} {p : ℕ} (hp : p.Prime) (hZ : Z < p) : sPart Z p = 1 := by
  unfold sPart
  have hf : p.primeFactors.filter (fun r : ℕ => (r : ℝ) ≤ Z) = ∅ := by
    rw [hp.primeFactors]
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl hr
    linarith
  rw [hf, Finset.prod_empty]

/-- `r(p) = p` for a prime `p > Z`. -/
lemma rPart_prime {Z : ℝ} {p : ℕ} (hp : p.Prime) (hZ : Z < p) : rPart Z p = p := by
  unfold rPart
  rw [sPart_prime hp hZ, Nat.div_one]

/-- The indicator of a prime `p ∈ (M, 2M]` with `p > Z` and `p > x^{1/5}` is admissible. -/
lemma adm_ind (x κ M : ℝ) (p : ℕ) (hp : p.Prime) (hx : 0 ≤ x) (hMp : M < p)
    (hp2 : (p : ℝ) ≤ 2 * M) (hZ : Real.exp (Real.log x ^ (1 - κ)) < p)
    (hU : x ^ (1 / 5 : ℝ) < p) : Adm x κ M (ind (p : ℤ)) := by
  refine ⟨0, max M ((p : ℝ) - 1), p, fun _ => -1, by simpa using hx, le_max_left _ _,
    max_le hMp.le (by linarith), hp2, fun _ => by simp, ?_⟩
  intro m
  by_cases hm : m = (p : ℤ)
  · subst hm
    have hcond : max M ((p : ℝ) - 1) < (((p : ℤ) : ℝ)) ∧ (((p : ℤ) : ℝ)) ≤ (p : ℝ) := by
      rw [Int.cast_natCast]
      exact ⟨max_lt hMp (by linarith), le_refl _⟩
    rw [ite_eq_left hcond, ind_self]
    simp only [Int.toNat_natCast, rPart_prime hp hZ, ArithmeticFunction.moebius_apply_prime hp,
      ite_eq_left hU]
    simp
  · have hcond : ¬ (max M ((p : ℝ) - 1) < (m : ℝ) ∧ (m : ℝ) ≤ (p : ℝ)) := by
      rintro ⟨h1, h2⟩
      have h1' : ((p : ℤ) - 1 : ℤ) < m := by
        have h3 : ((p : ℝ) - 1) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) h1
        have : (((p : ℤ) - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h2' : m ≤ (p : ℤ) := by
        have : (m : ℝ) ≤ (((p : ℤ)) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    rw [ite_eq_right hcond, ind_ne hm]

/-- A band of the paper's form with `w ≥ 1` and `c ≥ 2` contains a prime. -/
lemma band_has_prime (c w : ℝ) (hc : 2 ≤ c) (hw : 1 ≤ w) :
    ∃ p : ℕ, p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ∧ p.Prime := by
  have he1 : (1 : ℝ) ≤ Real.exp w := Real.one_le_exp (by linarith)
  obtain ⟨p, hp, h1, h2⟩ := exists_prime_real (Real.exp w) he1
  have h3 : Real.exp (c * w) = Real.exp w * Real.exp ((c - 1) * w) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : (2 : ℝ) ≤ Real.exp ((c - 1) * w) := by
    have h5 : (1 : ℝ) ≤ (c - 1) * w := by nlinarith
    have h6 : Real.exp 1 ≤ Real.exp ((c - 1) * w) := Real.exp_le_exp.mpr h5
    have h7 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    linarith
  have h8 : (p : ℝ) ≤ Real.exp (c * w) := by
    rw [h3]; nlinarith [Real.exp_pos w]
  have h9 : p ≤ ⌊Real.exp (c * w)⌋₊ := Nat.le_floor h8
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, h1⟩, hp⟩

/-- EngLive. -/
theorem engLive : EngLiveS.EngLive := by
  intro K0 _hK0 c κ θ C cX Cflat hc hκ hθ _hθκ hC hcX hCf
  have hc0 : 0 < c := by linarith
  have hCf0 : 0 < Cflat := by linarith
  have hApos : 0 < c * (8 * c) ^ K0 * Cflat := by positivity
  -- the conditions on `x`
  have ev0 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have ev1 : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)
  have ev2 : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (Real.log x)‖ ≤ (c * (8 * c) ^ K0 * Cflat)⁻¹ * ‖Real.log x ^ θ‖ :=
    ((isLittleO_log_rpow_atTop hθ).comp_tendsto Real.tendsto_log_atTop).def
      (inv_pos.mpr hApos)
  have ev3 : ∀ᶠ x : ℝ in atTop, cX⁻¹ ≤ x ^ (1 / 6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually_ge_atTop cX⁻¹
  have ev4 : ∀ᶠ x : ℝ in atTop, 3 < Real.log x ^ κ :=
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop).eventually_gt_atTop 3
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [ev0, ev1, ev2, ev3, ev4] with x h0 h1 h2 h3 h4
  have hx0 : 0 < x := by linarith
  -- `L = log x`
  have hL1 : 1 ≤ Real.log x := le_trans (Real.one_le_exp (by norm_num)) h1
  have hLpos : 0 < Real.log x := by linarith
  have hlogL : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogL0 : 0 ≤ Real.log (Real.log x) := by linarith
  have hLθ : 0 ≤ Real.log x ^ θ := Real.rpow_nonneg hLpos.le θ
  have hAlog : c * (8 * c) ^ K0 * Cflat * Real.log (Real.log x) ≤ Real.log x ^ θ := by
    rw [Real.norm_of_nonneg hlogL0, Real.norm_of_nonneg hLθ] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 hApos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul] at h5
  -- `M = x^{1/2}`, `N = x^{1/3}`
  have hM1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow h0 (by norm_num)
  have hN1 : 1 ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow h0 (by norm_num)
  have h6M : x ^ (1 / 6 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  have h6N : x ^ (1 / 6 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  have h5M : x ^ (1 / 5 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  have hNM : x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  have hMN : x ^ (1 / 2 : ℝ) * x ^ (1 / 3 : ℝ) ≤ cX * x := by
    have e1 : x ^ (1 / 2 : ℝ) * x ^ (1 / 3 : ℝ) = x ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have e2 : x = x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hpos : 0 < x ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
    rw [e1]
    calc x ^ (5 / 6 : ℝ) = cX * (x ^ (5 / 6 : ℝ) * cX⁻¹) := by
          rw [mul_left_comm, mul_inv_cancel₀ hcX.ne', mul_one]
      _ ≤ cX * (x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ)) := by gcongr
      _ = cX * x := by rw [← e2]
  -- `Z = exp(L^{1-κ}) < N`
  have hZ : Real.exp (Real.log x ^ (1 - κ)) < x ^ (1 / 3 : ℝ) := by
    have e3 : Real.log x ^ (1 - κ) * Real.log x ^ κ = Real.log x := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hpos : 0 < Real.log x ^ (1 - κ) := Real.rpow_pos_of_pos hLpos _
    have h6 : Real.log x ^ (1 - κ) * 3 < Real.log x ^ (1 - κ) * Real.log x ^ κ :=
      mul_lt_mul_of_pos_left h4 hpos
    have h5 : Real.log x ^ (1 - κ) < Real.log x * (1 / 3) := by linarith
    rw [Real.rpow_def_of_pos hx0]
    exact Real.exp_lt_exp.mpr h5
  -- the two primes
  obtain ⟨p, hp, hMp, hp2⟩ := exists_prime_real (x ^ (1 / 2 : ℝ)) hM1
  obtain ⟨q, hq, hNq, hq2⟩ := exists_prime_real (x ^ (1 / 3 : ℝ)) hN1
  have hZp : Real.exp (Real.log x ^ (1 - κ)) < p := by linarith
  have hZq : Real.exp (Real.log x ^ (1 - κ)) < q := by linarith
  have hUp : x ^ (1 / 5 : ℝ) < p := by linarith
  refine ⟨dat K0 c Cflat x, rfl, x ^ (1 / 2 : ℝ), x ^ (1 / 3 : ℝ), fun _ => 1, fun _ => 1,
    ind (p : ℤ), ind (q : ℤ), ?_, ?_, ?_, ?_, h6M, h6N, hMN, fun _ => by simp, fun _ => by simp,
    adm_ind x κ (x ^ (1 / 2 : ℝ)) p hp hx0.le hMp hp2 hZp hUp, ?_, ?_,
    ⟨(p : ℤ), by rw [ind_self]; exact one_ne_zero⟩, ⟨(q : ℤ), by rw [ind_self]; exact one_ne_zero⟩,
    ?_⟩
  · -- the band equation
    intro i
    rfl
  · -- the spacing `w_{i+1} ≥ 8c w_i`
    intro i j hij
    show 8 * c * wv c Cflat x i ≤ wv c Cflat x j
    unfold wv
    rw [← hij, pow_succ]
    apply le_of_eq
    ring
  · -- `C_♭ log L ≤ w_i`
    intro i
    show Cflat * Real.log (Real.log x) ≤ wv c Cflat x i
    unfold wv
    have h8c : (1 : ℝ) ≤ (8 * c) ^ (i : ℕ) := one_le_pow₀ (by linarith)
    have hnn : 0 ≤ Cflat * Real.log (Real.log x) := mul_nonneg hCf0.le hlogL0
    nlinarith
  · -- `c w_i ≤ L^θ`
    intro i
    show c * wv c Cflat x i ≤ Real.log x ^ θ
    unfold wv
    have hi : (8 * c) ^ (i : ℕ) ≤ (8 * c) ^ K0 :=
      pow_le_pow_right₀ (by linarith) (le_of_lt (show (i : ℕ) < K0 from i.isLt))
    have hnn : 0 ≤ c * Cflat * Real.log (Real.log x) :=
      mul_nonneg (mul_nonneg hc0.le hCf0.le) hlogL0
    calc c * ((8 * c) ^ (i : ℕ) * Cflat * Real.log (Real.log x))
        = (8 * c) ^ (i : ℕ) * (c * Cflat * Real.log (Real.log x)) := by ring
      _ ≤ (8 * c) ^ K0 * (c * Cflat * Real.log (Real.log x)) := mul_le_mul_of_nonneg_right hi hnn
      _ = c * (8 * c) ^ K0 * Cflat * Real.log (Real.log x) := by ring
      _ ≤ Real.log x ^ θ := hAlog
  · -- `β`: support in `(N, 2N]`, no prime factor `≤ Z`
    intro s hs
    have hsq : s = (q : ℤ) := by
      by_contra hne
      exact hs (ind_ne hne)
    subst hsq
    rw [Int.cast_natCast]
    refine ⟨hNq, hq2, ?_⟩
    intro r hr hrZ hdvd
    have hrq : r ∣ q := Int.natCast_dvd_natCast.mp hdvd
    have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    subst hreq
    linarith
  · -- `|β| ≤ L^C`
    intro s
    exact le_trans (norm_ind_le _ _) (Real.one_le_rpow hL1 hC)
  · -- every band has a prime
    intro i
    have hw1 : 1 ≤ wv c Cflat x i := by
      unfold wv
      have h8c : (1 : ℝ) ≤ (8 * c) ^ (i : ℕ) := one_le_pow₀ (by linarith)
      have h7 : 1 ≤ Cflat * Real.log (Real.log x) := by nlinarith
      nlinarith
    obtain ⟨r, hr, hrp⟩ := band_has_prime c (wv c Cflat x i) hc hw1
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hrp⟩⟩

end EngLive853
