import HeadPlan602
import Tau2Stmt
import DiscCnt650
import Audit626Shapes

/-!
# DiscT0Bound (n83; the paper line 947) from Prim (n60), Tau2 (n41), HnuBound (n54), PairCount (n70)

unit, fresh namespace `DiscT0B650`: the unit proof of T0Bound with the coefficient premise
`‖σ p‖ ≤ 1` in place of `‖σ p‖ = 1`; the only change is `‖sig σ n‖ ≤ 1` in place of `= 1`. Constant `C = 6912 * 4^K0 * ηm^2 * ψm`,
threshold `x0 = max x1 (4 e)` with `x1` the witness of `Prim`.
-/

namespace DiscT0B650

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead EngineHeadPlan

/-- The divisor-square sum up to `4MN/Y` is at most `108 MN L^3 / Y`. -/
theorem tau_sum_le (hTau : Tau2Stmt.Tau2) (x M N Y : ℝ) (hx : 4 * Real.exp 1 ≤ x) (hY : 1 ≤ Y)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ x ^ (2 : ℝ)) :
    (∑ j ∈ Finset.Icc 1 ⌊4 * M * N / Y⌋₊, ((j.divisors.card : ℕ) : ℝ) ^ 2) ≤
      108 * (M * N) * Real.log x ^ 3 / Y := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hL : 1 + Real.log 4 ≤ Real.log x := by
    have h1 : Real.log (4 * Real.exp 1) = Real.log 4 + 1 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have h2 := Real.log_le_log (by positivity) hx
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hY0 : 0 < Y := by linarith
  have hMN1 : 1 ≤ M * N := by nlinarith
  have hL0 : 0 ≤ Real.log x := by linarith
  by_cases hU : 4 * M * N / Y < 1
  · have h0 : ⌊4 * M * N / Y⌋₊ = 0 := Nat.floor_eq_zero.mpr hU
    rw [h0]
    simp only [zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
    have : 0 ≤ 108 * (M * N) * Real.log x ^ 3 := by positivity
    exact div_nonneg this hY0.le
  · have hU' : 1 ≤ 4 * M * N / Y := not_lt.mp hU
    refine (hTau (4 * M * N / Y) hU').trans ?_
    have hUle : 4 * M * N / Y ≤ 4 * (M * N) := by
      rw [← mul_assoc]; exact div_le_self (by positivity) hY
    have hlogU : Real.log (4 * M * N / Y) ≤ Real.log (4 * (M * N)) :=
      Real.log_le_log (by linarith) hUle
    have hlogMN : Real.log (M * N) ≤ 2 * Real.log x := by
      have h := Real.log_le_log (by linarith) hMN
      rwa [Real.log_rpow hx0] at h
    have hlog4MN : Real.log (4 * (M * N)) = Real.log 4 + Real.log (M * N) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlogU0 : 0 ≤ Real.log (4 * M * N / Y) := Real.log_nonneg hU'
    have hb : 1 + Real.log (4 * M * N / Y) ≤ 3 * Real.log x := by linarith
    have hb0 : 0 ≤ 1 + Real.log (4 * M * N / Y) := by linarith
    have hUnn : 0 ≤ 4 * M * N / Y := by linarith
    calc 4 * M * N / Y * (1 + Real.log (4 * M * N / Y)) ^ 3
        ≤ 4 * M * N / Y * (3 * Real.log x) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb 3) hUnn
      _ = 108 * (M * N) * Real.log x ^ 3 / Y := by ring

/-- `‖sig σ n‖ ≤ 1` for `σ` in the closed unit disc. -/
theorem norm_sig_le (σ : ℕ → ℂ) (hσ : ∀ p : ℕ, ‖σ p‖ ≤ 1) (n : ℕ) : ‖sig σ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hσ p)

theorem main (hPrim : EngineHeadPlan.Prim) (hTau : Tau2Stmt.Tau2) (hHnu : EngineHeadPlan.HnuBound)
    (hPC : EngineHeadPlan.PairCount) : Audit626Shapes.DiscT0Bound := by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψs hψc hψm hψT hψ4 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ hv0
  obtain ⟨x1, hP⟩ := hPrim ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψs hψc hψm hψT hψ4 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  refine ⟨6912 * 4 ^ K0 * ηm ^ 2 * ψm, max x1 (4 * Real.exp 1), ?_⟩
  intro x hx X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hαs hα hβs hβ
  have hPx := hP x (le_trans (le_max_left _ _) hx) X hX k M N Sa Sb α β hR hJ hV hM hN hMN hαs hα
    hβs hβ
  have hx4 : 4 * Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hB, -, -, -, hη, hηs, hψeq⟩ := hR
  obtain ⟨-, -, -, -, hY1, -⟩ := hB
  have hY0 : 0 < k.Y := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx4
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ 4 * Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hL : 1 + Real.log 4 ≤ Real.log x := by
    have h1 : Real.log (4 * Real.exp 1) = Real.log 4 + 1 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have h2 := Real.log_le_log (by positivity) hx4
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLpos : 0 < Real.log x := by linarith
  have hL0 : 0 ≤ Real.log x := hLpos.le
  have hM1 : 1 ≤ M := le_trans (Real.one_le_rpow hx1 (by norm_num)) hM
  have hN1 : 1 ≤ N := le_trans (Real.one_le_rpow hx1 (by norm_num)) hN
  have hψm0 : 0 ≤ ψm := le_trans (abs_nonneg _) (hψm 0)
  have hηm0 : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψ1m : ∀ u, |k.ψ1 u| ≤ ψm := by rw [hψeq]; exact hψm
  have hψ1T : ∀ u, T0 < |u| → k.ψ1 u = 0 := by rw [hψeq]; exact hψT
  set L := Real.log x with hLdef
  set H0 : ℝ := ψm * (4 * L ^ (3 * A0) / k.Y) with hH0
  have hLA : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hL0 _
  have hH0nn : 0 ≤ H0 := by
    have : 0 ≤ 4 * L ^ (3 * A0) / k.Y := div_nonneg (by linarith) hY0.le
    exact mul_nonneg hψm0 this
  have hHnuB : ∀ a b : ℕ, ‖Hnu k L A0 ν 0 a b‖ ≤ H0 := fun a b =>
    (hHnu k L A0 ψm T0 ν 0 a b hν hL0 hY0 hψ1m hψ1T).1
  set F : ℝ := 4 ^ K0 * (108 * (M * N) * L ^ 3 / k.Y) with hF
  have hFnn : 0 ≤ F := by
    have : 0 ≤ 108 * (M * N) * L ^ 3 := by
      have : 0 ≤ M * N := by nlinarith
      positivity
    exact mul_nonneg (by positivity) (div_nonneg this hY0.le)
  set E : ℝ := ηm ^ 2 * ((Sa * Sb) ^ 2 * H0 * F) with hE
  have hEnn : 0 ≤ E := by positivity
  -- the per-pair bound
  have hpair : ∀ a b : Tup X,
      ‖(if Nat.Coprime (aval a) (aval b) then
          sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
            (Dfull k L A0 ν α β M N (aval a) (aval b) - Dprim k L A0 ν α β M N (aval a) (aval b))
        else 0)‖ ≤
        E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then 1 else 0) := by
    intro a b
    by_cases hcop : Nat.Coprime (aval a) (aval b)
    · rw [if_pos hcop, norm_mul, norm_mul, Complex.norm_conj]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ (norm_sig_le σ hσ _) (norm_nonneg _) (norm_sig_le σ hσ _))) ?_
      rw [hPx a b hcop, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hη0 : k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) = 0
      · rw [hη0, abs_zero, zero_mul]
        exact mul_nonneg hEnn (by split_ifs <;> norm_num)
      · have ha_ne : k.η ((aval a : ℝ) / k.Y) ≠ 0 := left_ne_zero_of_mul hη0
        have hb_ne : k.η ((aval b : ℝ) / k.Y) ≠ 0 := right_ne_zero_of_mul hη0
        have haY : k.Y ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ 4 * k.Y := by
          have h := mt (hηs _) ha_ne
          rw [not_or, not_lt, not_lt] at h
          constructor
          · have := h.1; rwa [le_div_iff₀ hY0, one_mul] at this
          · have := h.2; rwa [div_le_iff₀ hY0] at this
        have hbY : k.Y ≤ (aval b : ℝ) ∧ (aval b : ℝ) ≤ 4 * k.Y := by
          have h := mt (hηs _) hb_ne
          rw [not_or, not_lt, not_lt] at h
          constructor
          · have := h.1; rwa [le_div_iff₀ hY0, one_mul] at this
          · have := h.2; rwa [div_le_iff₀ hY0] at this
        rw [if_pos ⟨haY.2, hbY.2⟩, mul_one]
        have habs : |k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y)| ≤ ηm ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hη _) (hη _) (abs_nonneg _) hηm0
        -- the termwise bound
        have hterm : ∀ m kk r s : ℤ,
            ‖(if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
                (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then
              -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                Hnu k L A0 ν 0 (aval a) (aval b))
            else 0)‖ ≤
              (Sa * Sb) ^ 2 * H0 *
                (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
          intro m kk r s
          by_cases h1 : ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
              (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0
          · rw [if_pos h1, if_pos h1.2, mul_one, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
              Complex.norm_conj, Complex.norm_conj]
            have h2 := hα m
            have h3 := hα r
            have h4 := hβ kk
            have h5 := hβ s
            have h6 := hHnuB (aval a) (aval b)
            calc ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ * ‖Hnu k L A0 ν 0 (aval a) (aval b)‖
                ≤ Sa * Sa * Sb * Sb * H0 := by
                  have hSa0 : 0 ≤ Sa := le_trans (norm_nonneg _) h2
                  have hSb0 : 0 ≤ Sb := le_trans (norm_nonneg _) h4
                  gcongr
              _ = (Sa * Sb) ^ 2 * H0 := by ring
          · rw [if_neg h1, norm_zero]
            exact mul_nonneg (mul_nonneg (sq_nonneg _) hH0nn) (by split_ifs <;> norm_num)
        -- the count
        have hT : ∀ j : ℕ, ((aval a : ℕ) : ℤ) * (j : ℤ) ≤ ⌊2 * M⌋ * ⌊2 * N⌋ →
            j ≤ ⌊4 * M * N / k.Y⌋₊ := by
          intro j hj
          apply Nat.le_floor
          have hj' : (((aval a : ℕ) : ℤ) * (j : ℤ) : ℝ) ≤ ((⌊2 * M⌋ * ⌊2 * N⌋ : ℤ) : ℝ) := by
            exact_mod_cast hj
          push_cast at hj'
          have hfM : (⌊2 * M⌋ : ℝ) ≤ 2 * M := Int.floor_le _
          have hfN : (⌊2 * N⌋ : ℝ) ≤ 2 * N := Int.floor_le _
          have hfM0 : (0 : ℝ) ≤ (⌊2 * M⌋ : ℝ) := by
            have : (0 : ℤ) ≤ ⌊2 * M⌋ := Int.floor_nonneg.mpr (by linarith)
            exact_mod_cast this
          have hfN0 : (0 : ℝ) ≤ (⌊2 * N⌋ : ℝ) := by
            have : (0 : ℤ) ≤ ⌊2 * N⌋ := Int.floor_nonneg.mpr (by linarith)
            exact_mod_cast this
          have hprod : (⌊2 * M⌋ : ℝ) * (⌊2 * N⌋ : ℝ) ≤ (2 * M) * (2 * N) :=
            mul_le_mul hfM hfN hfN0 (by linarith)
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          rw [le_div_iff₀ hY0]
          have h7 : (j : ℝ) * k.Y ≤ (j : ℝ) * (aval a : ℝ) := mul_le_mul_of_nonneg_left haY.1 hj0
          nlinarith
        have hA1 : 1 ≤ aval a := by
          have : (1 : ℝ) ≤ (aval a : ℝ) := le_trans hY1 haY.1
          exact_mod_cast this
        have hcnt := DiscCnt650.count_le (aval a) (aval b) hcop hA1 ⌊2 * M⌋ ⌊2 * N⌋
          ⌊4 * M * N / k.Y⌋₊ hT
        have htau : ∀ j : ℕ, ((aval a * j).divisors.card : ℝ) * ((aval b * j).divisors.card : ℝ) ≤
            4 ^ K0 * ((j.divisors.card : ℕ) : ℝ) ^ 2 := by
          intro j
          have ha := (DiscCnt650.tau_mul_le (aval a) j).trans
            (Nat.mul_le_mul_right _ (DiscCnt650.tau_aval_le X a))
          have hb := (DiscCnt650.tau_mul_le (aval b) j).trans
            (Nat.mul_le_mul_right _ (DiscCnt650.tau_aval_le X b))
          rw [hX] at ha hb
          have h8 : (aval a * j).divisors.card * (aval b * j).divisors.card ≤
              4 ^ K0 * j.divisors.card ^ 2 := by
            calc (aval a * j).divisors.card * (aval b * j).divisors.card
                ≤ (2 ^ K0 * j.divisors.card) * (2 ^ K0 * j.divisors.card) := Nat.mul_le_mul ha hb
              _ = 4 ^ K0 * j.divisors.card ^ 2 := by
                rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
          exact_mod_cast h8
        have hcount : (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0)) ≤ F := by
          refine hcnt.trans ?_
          refine (Finset.sum_le_sum (fun j _ => htau j)).trans ?_
          rw [← Finset.mul_sum, hF]
          exact mul_le_mul_of_nonneg_left (tau_sum_le hTau x M N k.Y hx4 hY1 hM1 hN1 hMN)
            (by positivity)
        have hsum : ‖∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              (if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
                  (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then
                -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                  Hnu k L A0 ν 0 (aval a) (aval b))
              else 0)‖ ≤ (Sa * Sb) ^ 2 * H0 * F := by
          calc _ ≤ ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                  (Sa * Sb) ^ 2 * H0 *
                    (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kk _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                exact hterm m kk r s
            _ = (Sa * Sb) ^ 2 * H0 * ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
                  ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                  ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                    (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
                simp only [Finset.mul_sum]
            _ ≤ (Sa * Sb) ^ 2 * H0 * F :=
                mul_le_mul_of_nonneg_left hcount (mul_nonneg (sq_nonneg _) hH0nn)
        calc |k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y)| * ‖_‖
            ≤ ηm ^ 2 * ((Sa * Sb) ^ 2 * H0 * F) :=
              mul_le_mul habs hsum (norm_nonneg _) (sq_nonneg _)
          _ = E := rfl
    · rw [if_neg hcop, norm_zero]
      exact mul_nonneg hEnn (by split_ifs <;> norm_num)
  -- assembly
  have hV0 : 0 ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV0]
  have hPC1 := (hPC X k.Y hY0.le).1
  have hsumE : (∑ a : Tup X, ∑ b : Tup X,
      E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then (1 : ℝ) else 0)) =
      E * ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * k.Y ∧ (aval ab.2 : ℝ) ≤ 4 * k.Y)).card : ℝ) := by
    simp only [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_boole, ← Finset.univ_product_univ, Finset.sum_product]
  have hrp : L ^ (3 * A0 + 3) = L ^ (3 * A0) * L ^ 3 := by
    rw [Real.rpow_add hLpos]; norm_num
  calc (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ‖_‖
      ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ∑ a : Tup X, ∑ b : Tup X,
          E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then (1 : ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV0)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        exact hpair a b
    _ = E * ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * k.Y ∧ (aval ab.2 : ℝ) ≤ 4 * k.Y)).card : ℝ)) := by
        rw [hsumE]; ring
    _ ≤ E * (16 * k.Y ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hEnn
        convert hPC1 using 4
    _ = 6912 * 4 ^ K0 * ηm ^ 2 * ψm * (M * N) * (Sa * Sb) ^ 2 * L ^ (3 * A0 + 3) := by
        rw [hrp, hE, hH0, hF]
        field_simp
        ring

end DiscT0B650
