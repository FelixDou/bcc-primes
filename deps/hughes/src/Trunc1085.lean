import Trunc1085I

/-!
# unit: `Cof2PlanB.ModelTypeI` (n62) and `Cof2Plan.T12Trunc` (n60).
-/

namespace Trunc1085

open Dirty EngineEnd Finset

/-- The shared numerical estimate, for `Good x` and a coefficient bound `B ≤ (2L)^6`. -/
theorem final_est {κ A : ℝ} {K0 fa : ℕ} {ν : ℤ} {x : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    (hG : Good κ A K0 fa ν x) (B : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ (2 * Real.log x) ^ 6) :
    B * (2 * Real.log x / Real.log 2) ^ K0 *
      (((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ))) *
      ((x ^ (1 / 100 : ℝ)) ^ (-(1 / Real.log (Rough.Zc x κ))) *
        ∏ p ∈ Pr (Rough.Zc x κ), (1 + Real.exp 1 / p))
      ≤ 1 * x * Real.log x ^ (-A) := by
  obtain ⟨hx1, _, _, _, hZ2, _, hL2, hmain⟩ := hG
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogZ : Real.log (Rough.Zc x κ) = L ^ (1 - κ) := by unfold Rough.Zc; rw [Real.log_exp]
  have hZL : 1 + Real.log (Rough.Zc x κ) ≤ 2 * L := by
    rw [hlogZ]
    have : L ^ (1 - κ) ≤ L := by
      calc L ^ (1 - κ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L := Real.rpow_one L
    linarith
  have hlogZ0 : 0 ≤ Real.log (Rough.Zc x κ) := by rw [hlogZ]; positivity
  have hp : 0 < L ^ (1 - κ) := Real.rpow_pos_of_pos hL0 _
  have hLk : L / L ^ (1 - κ) = L ^ κ := by
    have h := Real.rpow_add hL0 κ (1 - κ)
    rw [show κ + (1 - κ) = 1 by ring, Real.rpow_one] at h
    rw [div_eq_iff hp.ne']; exact h
  have hE : (x ^ (1 / 100 : ℝ)) ^ (-(1 / Real.log (Rough.Zc x κ))) =
      Real.exp (-(L ^ κ) / 100) := by
    rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0, hlogZ]
    congr 1
    rw [← hLk]; ring
  have hN1 : 1 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hNpos : (0 : ℝ) < ((⌊2 * x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN1
  have hNle : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hlogN : 1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 3 * L := by
    have h1 : Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hNpos hNle
    rw [Real.log_mul two_ne_zero hx0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  have hlogN0 : 0 ≤ 1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((⌊2 * x⌋₊ : ℕ) : ℝ) by exact_mod_cast hN1)
    linarith
  have hNN : ((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ)) ≤ 2 * x * (3 * L) :=
    mul_le_mul hNle hlogN hlogN0 (by linarith)
  have hNN0 : 0 ≤ ((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ)) :=
    mul_nonneg hNpos.le hlogN0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hBF0 : 0 ≤ (2 * L / Real.log 2) ^ K0 := pow_nonneg (div_nonneg (by linarith) hl2.le) _
  have hBF : (2 * L / Real.log 2) ^ K0 ≤ (3 * L) ^ K0 := by
    apply pow_le_pow_left₀ (div_nonneg (by linarith) hl2.le)
    rw [div_le_iff₀ hl2]
    have := Real.log_two_gt_d9
    nlinarith
  have hP0 : 0 ≤ ∏ p ∈ Pr (Rough.Zc x κ), (1 + Real.exp 1 / p) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hP : ∏ p ∈ Pr (Rough.Zc x κ), (1 + Real.exp 1 / p) ≤ (2 * L) ^ 8 := by
    refine (prod_one_add_div_le hZ2 (Real.exp_pos 1).le 8 ?_).trans ?_
    · have := Real.exp_one_lt_d9
      have := Real.exp_pos 1
      push_cast; nlinarith
    · exact pow_le_pow_left₀ (by linarith) hZL 8
  have hexp : 0 < Real.exp (-(L ^ κ) / 100) := Real.exp_pos _
  have h2L : 0 ≤ 2 * L := by linarith
  have h3L : 0 ≤ 3 * L := by linarith
  rw [hE]
  calc B * (2 * L / Real.log 2) ^ K0 *
        (((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ))) *
        (Real.exp (-(L ^ κ) / 100) * ∏ p ∈ Pr (Rough.Zc x κ), (1 + Real.exp 1 / p))
      ≤ (2 * L) ^ 6 * (3 * L) ^ K0 * (2 * x * (3 * L)) *
          (Real.exp (-(L ^ κ) / 100) * (2 * L) ^ 8) := by
        apply mul_le_mul (mul_le_mul (mul_le_mul hB hBF hBF0 (pow_nonneg h2L _)) hNN hNN0
          (mul_nonneg (pow_nonneg h2L _) (pow_nonneg h3L _)))
          (mul_le_mul_of_nonneg_left hP hexp.le) (mul_nonneg hexp.le hP0)
          (mul_nonneg (mul_nonneg (pow_nonneg h2L _) (pow_nonneg h3L _)) (by positivity))
    _ = x * ((2 * L) ^ 6 * (3 * L) ^ K0 * (2 * (3 * L)) *
          (Real.exp (-(L ^ κ) / 100) * (2 * L) ^ 8)) := by ring
    _ ≤ x * L ^ (-A) := mul_le_mul_of_nonneg_left hmain hx0.le
    _ = 1 * x * L ^ (-A) := by ring

/-- Conjunct (iii) of `Cof2PlanB.ModelTypeI`. -/
theorem conj_iii : ∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A →
    1 ≤ fa → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), Cof2Plan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2.Lw w) -
              Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.Wmod x fa ν w)‖ ≤
            C * x * Real.log x ^ (-A) := by
  intro c κ θ A fa K0 _ hκ hθ hθκ _ hfa Cflat _ ν hν
  have hκ1 : κ < 1 := by linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (good_eventually κ A K0 fa ν hκ hκ1)
  refine ⟨1, x0, fun x hx X hK ξ γ w _ hξ hγ hLw hwZ => ?_⟩
  have hG := hx0 x hx
  obtain ⟨hx1, hxν, hxfa, hMZ, hZ2, hML, hL2, hmain⟩ := hG
  have hwZ' : w ≤ Rough.Zc x κ := hwZ
  have hMw : ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ w := hML.trans hLw
  have hw2 : 2 ≤ w := hL2.trans hLw
  have hx0' : 0 < x := by linarith
  set F := fun n : ℕ => TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) with hFdef
  set cf := fun n : ℕ => Cof2.Lw w n - (if Nat.Coprime n (Cof2Plan.M0 fa ν) then
      (1 : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.Wmod x fa ν w y else 0) with hcfdef
  have hdiff : Cof2Plan.Sn X ξ γ fa ν x (Cof2.Lw w) -
      Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.Wmod x fa ν w) =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((cf n : ℝ) : ℂ) * F n := by
    rw [TI_eq X ξ γ fa ν x _ _ (Wmod_supp hx1 fa ν w)]
    unfold Cof2Plan.Sn
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hcfdef, hFdef]
    push_cast
    ring
  rw [hdiff]
  have hcZw : Rough.cZ w ≤ (2 * Real.log x) ^ 6 := by
    refine (cZ_le hw2).trans ?_
    have hlw : Real.log w ≤ Real.log (Rough.Zc x κ) := Real.log_le_log (by linarith) hwZ'
    have hlogZ : Real.log (Rough.Zc x κ) = Real.log x ^ (1 - κ) := by
      unfold Rough.Zc; rw [Real.log_exp]
    have : Real.log x ^ (1 - κ) ≤ Real.log x := by
      calc Real.log x ^ (1 - κ) ≤ Real.log x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Real.log x := Real.rpow_one _
    apply pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ w by linarith); linarith)
    linarith
  refine (master (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) hZ2 (by positivity) cf F (Rough.cZ w)
    ((2 * Real.log x / Real.log 2) ^ K0) (cZ_nonneg w)
    (pow_nonneg (div_nonneg (by linarith) (Real.log_pos one_lt_two).le) _) ?_ ?_).trans
    (final_est hκ hκ1 ⟨hx1, hxν, hxfa, hMZ, hZ2, hML, hL2, hmain⟩ (Rough.cZ w) (cZ_nonneg w) hcZw)
  · intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Ioc.1 hn).1; omega
    refine (coef_mod_le x hfa hν hMw hwZ' n hn0).trans ?_
    apply mul_le_mul_of_nonneg_left _ (cZ_nonneg w)
    exact Finset.single_le_sum (f := gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)))
      (fun d _ => gS_nonneg _ _ _) (Nat.mem_divisors_self n hn0)
  · intro n hn
    rw [← hK]
    exact F_bound hfa X hξ hγ hxν hxfa n hn

/-- n62: `Cof2PlanB.ModelTypeI`. -/
theorem modelTypeI : Cof2PlanB.ModelTypeI := ⟨conj_i, conj_ii, conj_iii⟩

/-- n60: `Cof2Plan.T12Trunc`. -/
theorem t12Trunc : Cof2Plan.T12Trunc := by
  intro c κ θ A fa K0 _ hκ hθ hθκ _ hfa Cflat _ ν hν
  have hκ1 : κ < 1 := by linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (good_eventually κ A K0 fa ν hκ hκ1)
  refine ⟨1, x0, fun x hx X hK ξ γ _ hξ hγ => ?_⟩
  obtain ⟨hx1, hxν, hxfa, hMZ, hZ2, hML, hL2, hmain⟩ := hx0 x hx
  have hx0' : 0 < x := by linarith
  set F := fun n : ℕ => TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) with hFdef
  set cf := fun n : ℕ => Cof2Plan.t1 x κ n - Cof2Plan.t2 x κ n -
      ((if Nat.Coprime n (Cof2Plan.M0 fa ν) then
          Real.log (n : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.W1a x κ fa ν y else 0) +
        (if Nat.Coprime n (Cof2Plan.M0 fa ν) then
          (1 : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.W1 x κ fa ν y else 0) -
        (if Nat.Coprime n (Cof2Plan.M0 fa ν) then
          (1 : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.W2 x κ fa ν y else 0)) with hcfdef
  have hdiff : Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.t1 x κ) - Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.t2 x κ) -
      (Cof2Plan.TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (Cof2Plan.W1a x κ fa ν) +
        Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.W1 x κ fa ν) -
        Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.W2 x κ fa ν)) =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((cf n : ℝ) : ℂ) * F n := by
    rw [TI_eq X ξ γ fa ν x _ _ (W1a_supp hx1 κ fa ν), TI_eq X ξ γ fa ν x _ _ (W1_supp hx1 κ fa ν),
      TI_eq X ξ γ fa ν x _ _ (W2_supp hx1 κ fa ν)]
    unfold Cof2Plan.Sn
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hcfdef, hFdef]
    push_cast
    ring
  rw [hdiff]
  have hB : 2 * Real.log (2 * x) ≤ (2 * Real.log x) ^ 6 := by
    rw [Real.log_mul two_ne_zero hx0'.ne']
    have h1 : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have := Real.log_two_lt_d9
    nlinarith
  have hB0 : 0 ≤ 2 * Real.log (2 * x) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
  refine (master (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) hZ2 (by positivity) cf F (2 * Real.log (2 * x))
    ((2 * Real.log x / Real.log 2) ^ K0) hB0
    (pow_nonneg (div_nonneg (by linarith) (Real.log_pos one_lt_two).le) _) ?_ ?_).trans
    (final_est hκ hκ1 ⟨hx1, hxν, hxfa, hMZ, hZ2, hML, hL2, hmain⟩ _ hB0 hB)
  · intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Ioc.1 hn).1; omega
    have hn2x : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).1 (mem_Ioc.1 hn).2
    have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hn2x
    have hG0 : 0 ≤ ∑ d ∈ n.divisors, gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) d :=
      Finset.sum_nonneg fun d _ => gS_nonneg _ _ _
    by_cases hc : Nat.Coprime n (Cof2Plan.M0 fa ν)
    · simp only [hcfdef, if_pos hc]
      refine (coef12_le x κ fa ν n hn0 hc).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hG0
    · simp only [hcfdef, if_neg hc]
      obtain ⟨h1, h2⟩ := t12_vanish x κ fa ν hn0 hc hfa hν hMZ
      rw [h1, h2]
      simp only [sub_zero, add_zero, abs_zero]
      exact mul_nonneg hB0 hG0
  · intro n hn
    rw [← hK]
    exact F_bound hfa X hξ hγ hxν hxfa n hn

end Trunc1085

