import ArcL2Plan

/-!
# unit: proof of `ArcsALPlan.MvMajFromCoef` (node n17; the paper lines 1062-1066)

`MvMajFromCoef := CoefBound → Tau2 → MV → MvMajBody`, with the three inputs as hypotheses.

Chain, with `L = log x`, `P = M N`, `J = ⌊4P⌋₊`, `k = J / s0` (natural division):
* CoefBound rewrites `Mal · Nbe` as `dpoly J a`, with `‖a n‖ ≤ L^C τ(n/s0)/P` on `s0 ∣ n`, else `0`.
* MV: `∫ ≤ (T + 4J(1 + log J)) Σ_{n ≤ J} ‖a n‖²`.
* Reindexing `n = s0 j`: `Σ_{n ≤ J} ‖a n‖² ≤ (L^C/P)² Σ_{j ≤ k} τ(j)²`.
* `k = 0`: the sum is `0`. `k ≥ 1`: Tau2 at `T = k` gives `Σ_{j ≤ k} τ(j)² ≤ k(1 + log k)³`,
 with `k ≤ 4P/s0` and `1 + log k ≤ 1 + log J ≤ 2L` once `x ≥ 4e·cX` (then `J ≤ x · x/e`).
* `4J(1 + log J) ≤ 32 P L`, and `T + 32 P L ≤ 32 L (P + T)` for `L ≥ 1`.
Hence `K = 1024`, `x0 = max(e, 4e·cX)`, depending only on `cX`.
-/

open Finset ArcsMV ArcsAL ArcsALPlan

namespace MvMajProof772

/-- Reindexing a sum over the multiples of `s0` in `[1, J]` by `n = s0 j`. -/
theorem sum_dvd_reindex (s0 : ℕ) (g : ℕ → ℝ) (J : ℕ) :
    ∑ n ∈ Icc 1 J, (if s0 ∣ n then g (n / s0) else 0) =
      ∑ j ∈ Icc 1 (J / s0), g j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ J + 1 by omega), ih, Nat.succ_div]
    by_cases h : s0 ∣ J + 1
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (J / s0))]
    · simp only [h, ↓reduceIte, add_zero]

/-- Sum of squares of coefficients bounded by `B τ(n/s0)` on multiples of `s0` and vanishing elsewhere. -/
theorem sum_sq_le (J s0 : ℕ) (a : ℕ → ℂ) (B : ℝ)
    (h : ∀ n : ℕ, ‖a n‖ ≤ if s0 ∣ n then B * (((n / s0).divisors.card : ℕ) : ℝ) else 0) :
    ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 ≤
      B ^ 2 * ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 := by
  calc ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2
      ≤ ∑ n ∈ Icc 1 J,
          (if s0 ∣ n then (B * (((n / s0).divisors.card : ℕ) : ℝ)) ^ 2 else 0) := by
        apply Finset.sum_le_sum
        intro n _
        have h1 := h n
        by_cases hn : s0 ∣ n
        · simp only [hn, ↓reduceIte] at h1 ⊢
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        · simp only [hn, ↓reduceIte] at h1 ⊢
          have h2 : ‖a n‖ = 0 := le_antisymm h1 (norm_nonneg _)
          rw [h2]
          norm_num
    _ = ∑ j ∈ Icc 1 (J / s0), (B * ((j.divisors.card : ℕ) : ℝ)) ^ 2 :=
        sum_dvd_reindex s0 (fun j => (B * ((j.divisors.card : ℕ) : ℝ)) ^ 2) J
    _ = B ^ 2 * ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- The analytic core: MV, Tau2 and the coefficient bound `B τ(n/s0) 1_{s0 ∣ n}`. -/
theorem core (hT2 : Tau2) (hMV : MV) (x cX P T0 T B : ℝ) (s0 J : ℕ) (a : ℕ → ℂ)
    (hcX : 0 < cX) (hx : 4 * Real.exp 1 * cX ≤ x) (hL : 1 ≤ Real.log x)
    (hP : 0 < P) (hPx : P ≤ cX * x) (hJ : (J : ℝ) ≤ 4 * P) (hs0 : 1 ≤ s0)
    (hT : 0 ≤ T)
    (h : ∀ n : ℕ, ‖a n‖ ≤ if s0 ∣ n then B * (((n / s0).divisors.card : ℕ) : ℝ) else 0) :
    (∫ t in T0..(T0 + T), ‖dpoly J a t‖ ^ 2) ≤
      1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
  have hxpos : 0 < x := by
    have : 0 < 4 * Real.exp 1 * cX := by positivity
    linarith
  have hmv := hMV J a T0 T hT
  have hS := sum_sq_le J s0 a B h
  have hS0 : 0 ≤ ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hs0pos : (0 : ℝ) < s0 := by exact_mod_cast hs0
  have hRHS0 : 0 ≤ 1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
    positivity
  rcases Nat.eq_zero_or_pos (J / s0) with hk | hk
  · -- No multiple of `s0` lies in `[1, J]`: every coefficient vanishes.
    rw [hk] at hS
    have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := rfl
    rw [hI, Finset.sum_empty, mul_zero] at hS
    have hS' : ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 = 0 := le_antisymm hS hS0
    rw [hS', mul_zero] at hmv
    linarith
  · -- `k = J / s0 ≥ 1`.
    have hsJ : s0 ≤ J := by
      have h1 := (Nat.le_div_iff_mul_le (show 0 < s0 by omega)).1 hk
      omega
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (le_trans hs0 hsJ)
    have hk1 : (1 : ℝ) ≤ ((J / s0 : ℕ) : ℝ) := by exact_mod_cast hk
    have htau := hT2 ((J / s0 : ℕ) : ℝ) hk1
    rw [Nat.floor_natCast] at htau
    have hkJ : ((J / s0 : ℕ) : ℝ) ≤ (J : ℝ) / s0 := Nat.cast_div_le
    have hk4 : ((J / s0 : ℕ) : ℝ) ≤ 4 * P / s0 :=
      le_trans hkJ (div_le_div_of_nonneg_right hJ hs0pos.le)
    -- `J ≤ x · (x / e)`, so `log J ≤ 2L - 1`.
    have hJx : (J : ℝ) ≤ x * (x / Real.exp 1) := by
      have h1 : 4 * cX ≤ x / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]
        linarith
      calc (J : ℝ) ≤ 4 * P := hJ
        _ ≤ 4 * (cX * x) := by linarith
        _ = x * (4 * cX) := by ring
        _ ≤ x * (x / Real.exp 1) := by gcongr
    have hlogJ : Real.log (J : ℝ) ≤ 2 * Real.log x - 1 := by
      have h1 := Real.log_le_log (by linarith) hJx
      rw [Real.log_mul hxpos.ne' (by positivity),
        Real.log_div hxpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have hlogk : Real.log ((J / s0 : ℕ) : ℝ) ≤ Real.log (J : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self J s0)
    have hlogk0 : 0 ≤ Real.log ((J / s0 : ℕ) : ℝ) := Real.log_nonneg hk1
    have hlogJ0 : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg hJ1
    -- Tau2 at `T = k`.
    have hsum : ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 ≤
        4 * P / s0 * (2 * Real.log x) ^ 3 := by
      calc _ ≤ ((J / s0 : ℕ) : ℝ) * (1 + Real.log ((J / s0 : ℕ) : ℝ)) ^ 3 := htau
        _ ≤ 4 * P / s0 * (2 * Real.log x) ^ 3 := by
          gcongr
          linarith
    -- The length factor of MV.
    have hA : T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) ≤ T + 32 * P * Real.log x := by
      have h1 : 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) ≤ 4 * (4 * P) * (2 * Real.log x) := by
        gcongr
        linarith
      linarith
    have hA0 : 0 ≤ T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) := by positivity
    have hS2 : ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 ≤ B ^ 2 * (4 * P / s0 * (2 * Real.log x) ^ 3) :=
      le_trans hS (mul_le_mul_of_nonneg_left hsum (sq_nonneg B))
    have hL0 : 0 ≤ Real.log x := by linarith
    calc (∫ t in T0..(T0 + T), ‖dpoly J a t‖ ^ 2)
        ≤ (T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ))) * ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 := hmv
      _ ≤ (T + 32 * P * Real.log x) * (B ^ 2 * (4 * P / s0 * (2 * Real.log x) ^ 3)) :=
          mul_le_mul hA hS2 hS0 (le_trans hA0 hA)
      _ = 32 * B ^ 2 * Real.log x ^ 3 * P * (T + 32 * P * Real.log x) / s0 := by ring
      _ ≤ 32 * B ^ 2 * Real.log x ^ 3 * P * (32 * Real.log x * (P + T)) / s0 := by
          gcongr
          nlinarith
      _ = 1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
          field_simp
          ring

/-- `L^(2C+4) = (L^C)^2 L^4` for `L > 0`. -/
theorem rpow_split (L C : ℝ) (hL : 0 < L) :
    L ^ (2 * C + 4) = (L ^ C) ^ 2 * L ^ 4 := by
  rw [Real.rpow_add hL, mul_comm 2 C, Real.rpow_mul hL.le]
  norm_num

/-- The bound for an arbitrary function equal to `dpoly ⌊4MN⌋₊ a` with CoefBound's coefficient bound. -/
theorem bound_of_coef (hT2 : Tau2) (hMV : MV) (C x cX M N T0 T : ℝ) (s0 : ℕ) (a : ℕ → ℂ)
    (F : ℝ → ℂ) (hcX : 0 < cX) (hx : 4 * Real.exp 1 * cX ≤ x) (hL : 1 ≤ Real.log x)
    (hM : 0 < M) (hN : 0 < N) (hMN : M * N ≤ cX * x) (hs0 : 1 ≤ s0) (hT : 0 ≤ T)
    (hid : ∀ t : ℝ, F t = dpoly ⌊4 * (M * N)⌋₊ a t)
    (hbd : ∀ n : ℕ, ‖a n‖ ≤
      if s0 ∣ n then Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N) else 0) :
    (∫ t in T0..(T0 + T), ‖F t‖ ^ 2) ≤
      1024 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
  have hP : 0 < M * N := mul_pos hM hN
  have hJ : ((⌊4 * (M * N)⌋₊ : ℕ) : ℝ) ≤ 4 * (M * N) := Nat.floor_le (by positivity)
  have hbd' : ∀ n : ℕ, ‖a n‖ ≤
      if s0 ∣ n then Real.log x ^ C / (M * N) * (((n / s0).divisors.card : ℕ) : ℝ) else 0 := by
    intro n
    have h1 := hbd n
    by_cases hn : s0 ∣ n
    · simp only [hn, ↓reduceIte] at h1 ⊢
      calc ‖a n‖ ≤ Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N) := h1
        _ = Real.log x ^ C / (M * N) * (((n / s0).divisors.card : ℕ) : ℝ) := by ring
    · simp only [hn, ↓reduceIte] at h1 ⊢
      exact h1
  have hint : (∫ t in T0..(T0 + T), ‖F t‖ ^ 2) =
      ∫ t in T0..(T0 + T), ‖dpoly ⌊4 * (M * N)⌋₊ a t‖ ^ 2 := by
    simp only [hid]
  rw [hint]
  have hcore := core hT2 hMV x cX (M * N) T0 T (Real.log x ^ C / (M * N)) s0
    ⌊4 * (M * N)⌋₊ a hcX hx hL hP hMN hJ hs0 hT hbd'
  have hLpos : 0 < Real.log x := by linarith
  calc (∫ t in T0..(T0 + T), ‖dpoly ⌊4 * (M * N)⌋₊ a t‖ ^ 2)
      ≤ 1024 * (Real.log x ^ C / (M * N)) ^ 2 * (M * N) ^ 2 * Real.log x ^ 4 / (s0 : ℝ) *
          (1 + T / (M * N)) := hcore
    _ = 1024 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
        rw [rpow_split (Real.log x) C hLpos]
        field_simp

/-- **n17** `ArcsALPlan.MvMajFromCoef`: `CoefBound → Tau2 → MV → MvMajBody`,
with `K = 1024` and `x0 = max(e, 4e·cX)`. -/
theorem main : MvMajFromCoef := by
  intro hCB hT2 hMV C cX hC hcX
  refine ⟨1024, max (Real.exp 1) (4 * Real.exp 1 * cX), ?_⟩
  intro x hx M N T0 T q s0 χm χk α β hs0 hM hN hMN hT hαs hαb hβs hβb
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxc : 4 * Real.exp 1 * cX ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hxe
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  obtain ⟨hid, hbd⟩ := hCB C x M N hC hL1 hMpos hNpos q s0 χm χk α β hs0 hαs hαb hβs hβb
  exact bound_of_coef hT2 hMV C x cX M N T0 T s0 _
    (fun t => Mal M q s0 χm α t * Nbe N q χk β t) hcX hxc hL1 hMpos hNpos hMN hs0 hT hid hbd

end MvMajProof772
