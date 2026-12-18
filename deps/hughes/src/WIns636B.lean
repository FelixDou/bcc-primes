import WIns636A

/-!
# WIns (the paper lines 1031-1035): regime and counting lemmas

Fresh namespace `WIns636`; the frozen `HeadPlan602` is imported (through `WIns636A`) by name, and nothing
it defines is restated.

* `regime` : for `x ≥ exp(1 + 3|ν| + 144 cθ²)`, `L = log x`: `1 + 3|ν| ≤ L`, `M, N > 0`,
 `L/3 ≤ log MN ≤ 2L`, `|ν| < MN`, `Y⁴ ≤ MN` (from `log Y ≤ cθ L^θ`, `2θ ≤ 1`).
* `jbound` : `0 ≤ J ≤ L^κ`, `L ≥ 1`, `2κ ≤ 1` give `J ≤ L` and `J² ≤ L`.
* `band_facts` : under `BHyp`'s band description and spacing, `Cflat ≥ 1`, `L ≥ 1`: every band prime is
 `≥ BFirst` and `> L`.
* `weight_le` : from `WIn`, `0 ≤ 1 - w ≤ 2 K0 L / (f v0)`.
* `bnd_le` : the `PairBound` right side is at most `(Sa Sb)² (MN/Y) 343 L³ P0 L^{3A0}`.
* `final_eq` : `16 Y² (W (ηm² B')) = C (Y M N) (Sa Sb)² L^{3A0+4} f⁻¹`.
* `sum_le` : a `V`-normalized double sum over `Tup X` whose terms are bounded by `c0` on the pairs
 `a, b ≤ 4Y` and vanish elsewhere is at most `16 Y² c0`, by `PairCount (i)`.
-/

namespace WIns636

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- The size facts in the regime `x ≥ exp(1 + 3|ν| + 144 cθ²)`. -/
theorem regime (ν : ℤ) (θ cθ x M N Y : ℝ) (hθ2 : θ + θ ≤ 1)
    (hx : Real.exp (1 + 3 * |(ν : ℝ)| + 144 * cθ ^ 2) ≤ x)
    (hM : x ^ (1 / 6 : ℝ) ≤ M) (hN : x ^ (1 / 6 : ℝ) ≤ N) (hMN : M * N ≤ x ^ (2 : ℝ))
    (hY1 : 1 ≤ Y) (hlogY : Real.log Y ≤ cθ * Real.log x ^ θ) :
    1 + 3 * |(ν : ℝ)| ≤ Real.log x ∧ 0 < M ∧ 0 < N ∧ Real.log x / 3 ≤ Real.log (M * N) ∧
      Real.log (M * N) ≤ 2 * Real.log x ∧ |(ν : ℝ)| < M * N ∧ Y ^ 4 ≤ M * N := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : 1 + 3 * |(ν : ℝ)| + 144 * cθ ^ 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hcθ2 : 0 ≤ cθ ^ 2 := sq_nonneg _
  have hνabs : 0 ≤ |(ν : ℝ)| := abs_nonneg _
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hx6 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hM0 : 0 < M := lt_of_lt_of_le hx6 hM
  have hN0 : 0 < N := lt_of_lt_of_le hx6 hN
  have hMN0 : 0 < M * N := mul_pos hM0 hN0
  have hlogx6 : Real.log (x ^ (1 / 6 : ℝ)) = 1 / 6 * Real.log x := Real.log_rpow hxpos _
  have hlogM : 1 / 6 * Real.log x ≤ Real.log M := by
    rw [← hlogx6]
    exact Real.log_le_log hx6 hM
  have hlogN : 1 / 6 * Real.log x ≤ Real.log N := by
    rw [← hlogx6]
    exact Real.log_le_log hx6 hN
  have hlogMN : Real.log (M * N) = Real.log M + Real.log N := Real.log_mul hM0.ne' hN0.ne'
  have hlogMN_lo : Real.log x / 3 ≤ Real.log (M * N) := by
    rw [hlogMN]
    linarith
  have hlogMN_hi : Real.log (M * N) ≤ 2 * Real.log x := by
    have h1 := Real.log_le_log hMN0 hMN
    rwa [Real.log_rpow hxpos] at h1
  have hνMN : |(ν : ℝ)| < M * N := by
    have h1 : Real.log (M * N) + 1 ≤ M * N := by
      have h2 := Real.add_one_le_exp (Real.log (M * N))
      rwa [Real.exp_log hMN0] at h2
    linarith
  have hY4 : Y ^ 4 ≤ M * N := by
    have hu : Real.log x ^ θ * Real.log x ^ θ ≤ Real.log x := by
      rw [← Real.rpow_add hL0]
      calc Real.log x ^ (θ + θ) ≤ Real.log x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 hθ2
        _ = Real.log x := Real.rpow_one _
    have h144 : 144 * cθ ^ 2 ≤ Real.log x := by linarith
    have h12 : 12 * cθ * Real.log x ^ θ ≤ Real.log x := by
      nlinarith [sq_nonneg (12 * cθ - Real.log x ^ θ)]
    have hlog4 : Real.log (Y ^ 4) ≤ Real.log (M * N) := by
      rw [Real.log_pow]
      push_cast
      linarith
    have hY0 : 0 < Y ^ 4 := by positivity
    exact (Real.log_le_log_iff hY0 hMN0).mp hlog4
  exact ⟨by linarith, hM0, hN0, hlogMN_lo, hlogMN_hi, hνMN, hY4⟩

/-- `0 ≤ J ≤ L^κ`, `L ≥ 1` and `2κ ≤ 1` give `J ≤ L` and `J² ≤ L`. -/
theorem jbound (J L κ : ℝ) (hJ0 : 0 ≤ J) (hJL : J ≤ L ^ κ) (hL1 : 1 ≤ L) (hκ2 : κ + κ ≤ 1)
    (hκ : 0 < κ) : J ≤ L ∧ J ^ 2 ≤ L := by
  have hL0 : 0 < L := by linarith
  have h1 : J ^ 2 ≤ (L ^ κ) ^ 2 := pow_le_pow_left₀ hJ0 hJL 2
  have h2 : (L ^ κ) ^ 2 ≤ L := by
    rw [sq, ← Real.rpow_add hL0]
    calc L ^ (κ + κ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hκ2
      _ = L := Real.rpow_one _
  have h3 : L ^ κ ≤ L := by
    calc L ^ κ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := Real.rpow_one _
  exact ⟨le_trans hJL h3, le_trans h1 h2⟩

/-- Under `BHyp`'s band description and spacing, with `Cflat ≥ 1` and `L ≥ 1`, every band prime is at
least `BFirst` and exceeds `L`. -/
theorem band_facts (K0 : ℕ) (hK0 : 1 ≤ K0) (c Cflat L : ℝ) (X : Data) (hX : X.K = K0) (hc : 2 ≤ c)
    (hCf1 : 1 ≤ Cflat) (hL1 : 1 ≤ L)
    (hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hflat : ∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) :
    (∀ i : Fin X.K, ∀ p ∈ P X i, BFirst K0 hK0 X hX ≤ (p : ℝ)) ∧
      (∀ i : Fin X.K, ∀ p ∈ P X i, L < (p : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hw0 : ∀ i : Fin X.K, 0 ≤ X.w i := fun i =>
    le_trans (mul_nonneg (by linarith) hlogL) (hflat i)
  have hwL : ∀ i : Fin X.K, Real.log L ≤ X.w i := fun i => by
    have h1 := hflat i
    have h2 : 0 ≤ (Cflat - 1) * Real.log L := mul_nonneg (by linarith) hlogL
    linarith
  have hfirst := w_first_le K0 hK0 c X hX hc hsp hw0
  refine ⟨fun i p hp => ?_, fun i p hp => ?_⟩
  · have h1 := band_gt X c hband i p hp
    have h2 : BFirst K0 hK0 X hX ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr (hfirst i)
    linarith
  · have h1 := band_gt X c hband i p hp
    have h2 : L ≤ Real.exp (X.w i) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
        _ ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr (hwL i)
    linarith

/-- From `WIn`: `0 ≤ 1 - w(a,b) ≤ 2 K0 L / (f v0)` when band primes are `≥ f`, `0 < v0 ≤ V_i`,
`J ≤ L`, `J² ≤ L`. -/
theorem weight_le (hW : WIn) (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Data) (hX : X.K = K0) (v0 L : ℝ)
    (hv0 : 0 < v0) (hV : ∀ i : Fin X.K, v0 ≤ Vb X i)
    (hPf : ∀ i : Fin X.K, ∀ p ∈ P X i, BFirst K0 hK0 X hX ≤ (p : ℝ))
    (hJ1 : (X.J : ℝ) ≤ L) (hJ2 : (X.J : ℝ) ^ 2 ≤ L) (a b : Tup X) :
    0 ≤ 1 - wAB X a b ∧ 1 - wAB X a b ≤ 2 * K0 * L / (BFirst K0 hK0 X hX * v0) := by
  have hf0 : 0 < BFirst K0 hK0 X hX := Real.exp_pos _
  obtain ⟨_, hw1, _⟩ := hW X a b
  refine ⟨by linarith, ?_⟩
  have h1 := one_sub_w_le hW X a b (BFirst K0 hK0 X hX) v0 hf0 hv0 hV hPf
  have hK : (X.K : ℝ) = K0 := by exact_mod_cast hX
  rw [hK] at h1
  have h2 : ((X.J : ℝ) ^ 2 + 3 * X.J) / 2 ≤ 2 * L := by linarith
  have hfv : 0 < BFirst K0 hK0 X hX * v0 := mul_pos hf0 hv0
  have h3 : 0 < 1 / (BFirst K0 hK0 X hX * v0) := by positivity
  have hK0r : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  calc 1 - wAB X a b
      ≤ (K0 : ℝ) * (((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (BFirst K0 hK0 X hX * v0))) := h1
    _ ≤ (K0 : ℝ) * (2 * L * (1 / (BFirst K0 hK0 X hX * v0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3.le) hK0r
    _ = 2 * K0 * L / (BFirst K0 hK0 X hX * v0) := by ring

/-- The `PairBound` right side against `(Sa Sb)² (MN/Y) 343 L³ P0 L^{3A0}`. -/
theorem bnd_le (Sa Sb M N Y L A0 ψm T0 v : ℝ) (hMNY : 0 ≤ M * N / Y) (hL1 : 1 ≤ L)
    (hlo : 0 ≤ Real.log (M * N)) (hhi : Real.log (M * N) ≤ 2 * L) (hA0 : 0 ≤ A0)
    (hψm : 0 ≤ ψm) (hT0 : 0 ≤ T0) (hv : 0 ≤ v) :
    (Sa * Sb) ^ 2 * (M * N / Y) * (5 + Real.log (M * N)) ^ 3 *
        (120 + 16 * ψm * (2 * T0 * v + 1) * L ^ (3 * A0)) ≤
      (Sa * Sb) ^ 2 * (M * N / Y) * (343 * L ^ 3) *
        ((120 + 16 * ψm * (2 * T0 * v + 1)) * L ^ (3 * A0)) := by
  have h5 : 0 ≤ 5 + Real.log (M * N) := by linarith
  have h7 : 5 + Real.log (M * N) ≤ 7 * L := by linarith
  have h3 : (5 + Real.log (M * N)) ^ 3 ≤ 343 * L ^ 3 := by
    calc (5 + Real.log (M * N)) ^ 3 ≤ (7 * L) ^ 3 := pow_le_pow_left₀ h5 h7 3
      _ = 343 * L ^ 3 := by ring
  have hLA1 : 1 ≤ L ^ (3 * A0) := Real.one_le_rpow hL1 (by linarith)
  have hQ : 0 ≤ 16 * ψm * (2 * T0 * v + 1) := by
    have : 0 ≤ 2 * T0 * v + 1 := by
      have := mul_nonneg hT0 hv
      linarith
    have h16 : 0 ≤ 16 * ψm := by linarith
    exact mul_nonneg h16 this
  have hP : 120 + 16 * ψm * (2 * T0 * v + 1) * L ^ (3 * A0) ≤
      (120 + 16 * ψm * (2 * T0 * v + 1)) * L ^ (3 * A0) := by
    nlinarith
  have hP1 : 0 ≤ 120 + 16 * ψm * (2 * T0 * v + 1) * L ^ (3 * A0) := by
    have : 0 ≤ 16 * ψm * (2 * T0 * v + 1) * L ^ (3 * A0) := mul_nonneg hQ (by linarith)
    linarith
  have hSS : 0 ≤ (Sa * Sb) ^ 2 * (M * N / Y) := mul_nonneg (sq_nonneg _) hMNY
  have hL3 : 0 ≤ 343 * L ^ 3 := by
    have : 0 ≤ L := by linarith
    positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hSS) hP hP1 (mul_nonneg hSS hL3)

/-- The final algebra. -/
theorem final_eq (K0 ηm P0 v0 Y M N Sa Sb L A0 f : ℝ) (hY : 0 < Y) (hL : 0 < L) (hf : 0 < f)
    (hv0 : 0 < v0) :
    16 * Y ^ 2 * (2 * K0 * L / (f * v0) *
        (ηm ^ 2 * ((Sa * Sb) ^ 2 * (M * N / Y) * (343 * L ^ 3) * (P0 * L ^ (3 * A0))))) =
      10976 * K0 * ηm ^ 2 * P0 / v0 * (Y * M * N) * (Sa * Sb) ^ 2 * L ^ (3 * A0 + 4) * f⁻¹ := by
  have hLpow : L ^ (3 * A0 + 4) = L ^ (3 * A0) * L ^ (4 : ℕ) := by
    rw [Real.rpow_add hL, Real.rpow_ofNat]
  rw [hLpow]
  field_simp
  ring

open Classical in
/-- A `V`-normalized double sum over `Tup X`, with terms bounded by `c0` on the pairs `a, b ≤ 4Y` and
zero elsewhere, is at most `16 Y² c0` (`PairCount (i)`). -/
theorem sum_le (hPC : EngineHeadPlan.PairCount) (X : Data) (Y c0 : ℝ) (hY : 0 ≤ Y) (hc0 : 0 ≤ c0)
    (hV : ∀ i : Fin X.K, 0 < Vb X i) (F : Tup X → Tup X → ℂ)
    (hF : ∀ a b : Tup X, ‖F a b‖ ≤
      if (aval a : ℝ) ≤ 4 * Y ∧ (aval b : ℝ) ≤ 4 * Y then c0 else 0) :
    ‖((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ * ∑ a : Tup X, ∑ b : Tup X, F a b‖ ≤
      16 * Y ^ 2 * c0 := by
  have hPi : 0 < (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) :=
    Finset.prod_pos fun i _ => pow_pos (hV i) 2
  have hcount := (hPC X Y hY).1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPi]
  have hsum : ‖∑ a : Tup X, ∑ b : Tup X, F a b‖ ≤
      ((Finset.univ.filter (fun ab : Tup X × Tup X =>
        (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) * c0 := by
    calc ‖∑ a : Tup X, ∑ b : Tup X, F a b‖
        ≤ ∑ a : Tup X, ∑ b : Tup X,
            (if (aval a : ℝ) ≤ 4 * Y ∧ (aval b : ℝ) ≤ 4 * Y then c0 else 0) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
          exact hF a b
      _ = ((Finset.univ.filter (fun ab : Tup X × Tup X =>
            (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) * c0 := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
  calc (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ‖∑ a : Tup X, ∑ b : Tup X, F a b‖
      ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ *
          (((Finset.univ.filter (fun ab : Tup X × Tup X =>
            (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) * c0) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hPi.le)
    _ = ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ *
          ((Finset.univ.filter (fun ab : Tup X × Tup X =>
            (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ)) * c0 := by ring
    _ ≤ 16 * Y ^ 2 * c0 := mul_le_mul_of_nonneg_right hcount hc0

end WIns636
