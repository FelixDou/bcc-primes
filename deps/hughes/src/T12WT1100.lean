import Cof2T12K

/-!
# unit: Lean proof of `Cof2T12K.T12Weights` (n110) from `Cof2Plan.PrimeBounds` (n54)

Fresh module `T12WT1100`, fresh namespace `Cof2T12WT1100`; imports the frozen `Cof2T12K` by name and restates
none of its definitions. The theorem assumes exactly n54's frozen statement `Cof2Plan.PrimeBounds`
(gate: `--uses n54`); only its second conjunct (the Mertens product bound) is used, for `cZ(w) ≤ C log w`.
Follows steps 5-8 of the written proof n86 and the route of n110:

* coprimality: `Z = exp(L^{1-κ}) ≥ M0 = 2𝔞|ν|` once `L ≥ M0^{1/(1-κ)}` (`κ < 1`); an `R_Z`-rough `d ≠ 0` is then
 coprime to `M0`, and `e` with `μ_E(e) ≠ 0` is coprime to `M0` by `Pfr`; `Wmod` by `Pfr` for every `w`;
* size: `|W1a y| ≤ τ(y)`, `|W1 y| ≤ τ(y) L/5`, `|W2 y| ≤ τ_3(y) L/5` (`Λ(l) ≤ log l ≤ log U = L/5`),
 `|Wmod w y| ≤ cZ(w) ≤ C log w ≤ C L ≤ L^3` (`L ≤ w ≤ Z`, `L ≥ max 3 C`), and `τ(y) ≤ τ_3(y)`.
Threshold: `x0 = exp(max 3 (max C (M0^{1/(1-κ)})))`.
-/

namespace Cof2T12WT1100

open Cof2Plan Cof2T12 Finset

theorem abs_mu_le (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem abs_muE_le (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (e : ℕ) : |muE x fa ν w e| ≤ 1 := by
  unfold muE
  split_ifs
  · exact abs_mu_le e
  · simp

theorem RZ_bounds (Z : ℝ) (d : ℕ) : 0 ≤ ArcsMS.RZ Z d ∧ ArcsMS.RZ Z d ≤ 1 := by
  unfold ArcsMS.RZ
  split_ifs <;> norm_num

theorem abs_RZ_le (Z : ℝ) (d : ℕ) : |ArcsMS.RZ Z d| ≤ 1 := by
  have h := RZ_bounds Z d
  rw [abs_of_nonneg h.1]
  exact h.2

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

theorem coprime_of_RZ (Z : ℝ) (M : ℕ) (hM : 0 < M) (hZ : (M : ℝ) ≤ Z) (d : ℕ) (hd0 : d ≠ 0)
    (hd : ArcsMS.RZ Z d ≠ 0) : Nat.Coprime d M := by
  unfold ArcsMS.RZ at hd
  by_cases h : ∀ p ∈ d.primeFactors, Z < (p : ℝ)
  · apply Nat.coprime_of_dvd
    intro p hp hpd hpM
    have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
    have h1 := h p hmem
    have h2 : p ≤ M := Nat.le_of_dvd hM hpM
    have h3 : (p : ℝ) ≤ M := by exact_mod_cast h2
    linarith
  · rw [if_neg h] at hd
    exact absurd rfl hd

theorem coprime_of_muE (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (e : ℕ) (h : muE x fa ν w e ≠ 0) :
    Nat.Coprime e (M0 fa ν) := by
  unfold muE at h
  by_cases hP : Pfr fa ν w e ∧ (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
  · exact hP.1.2.1
  · rw [if_neg hP] at h
    exact absurd rfl h

theorem RZ_ne_of (x : ℝ) (Z : ℝ) (a : ℕ → ℝ) (d : ℕ)
    (h : (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then a d * ArcsMS.RZ Z d else 0) ≠ 0) : ArcsMS.RZ Z d ≠ 0 := by
  by_cases hc : (d : ℝ) ≤ x ^ (1 / 5 : ℝ)
  · rw [if_pos hc] at h
    exact right_ne_zero_of_mul h
  · rw [if_neg hc] at h
    exact absurd rfl h

theorem W1a_cop (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hM : 0 < M0 fa ν) (hZ : ((M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ)
    (y : ℕ) (hy : W1a x κ fa ν y ≠ 0) : Nat.Coprime y (M0 fa ν) := by
  unfold W1a at hy
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨hdy, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hRZ := RZ_ne_of x _ mu d (left_ne_zero_of_mul hne)
  have hcd := coprime_of_RZ _ _ hM hZ d hd0 hRZ
  have hce := coprime_of_muE x fa ν _ _ (right_ne_zero_of_mul hne)
  rw [← Nat.mul_div_cancel' hdy]
  exact Nat.Coprime.mul_left hcd hce

theorem W1_cop (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hM : 0 < M0 fa ν) (hZ : ((M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ)
    (y : ℕ) (hy : W1 x κ fa ν y ≠ 0) : Nat.Coprime y (M0 fa ν) := by
  unfold W1 at hy
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (neg_ne_zero.mp hy)
  obtain ⟨hdy, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have h1 := left_ne_zero_of_mul hne
  have hRZ : ArcsMS.RZ (Rough.Zc x κ) d ≠ 0 := by
    by_cases hc : (d : ℝ) ≤ x ^ (1 / 5 : ℝ)
    · rw [if_pos hc] at h1
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    · rw [if_neg hc] at h1
      exact absurd rfl h1
  have hcd := coprime_of_RZ _ _ hM hZ d hd0 hRZ
  have hce := coprime_of_muE x fa ν _ _ (right_ne_zero_of_mul hne)
  rw [← Nat.mul_div_cancel' hdy]
  exact Nat.Coprime.mul_left hcd hce

theorem W2_cop (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hM : 0 < M0 fa ν) (hZ : ((M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ)
    (y : ℕ) (hy : W2 x κ fa ν y ≠ 0) : Nat.Coprime y (M0 fa ν) := by
  unfold W2 at hy
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨hdy, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hRZ := RZ_ne_of x _ mu d (left_ne_zero_of_mul hne)
  obtain ⟨l, hl, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  obtain ⟨hly, _⟩ := Nat.mem_divisors.mp hl
  have hl0 : l ≠ 0 := (Nat.pos_of_mem_divisors hl).ne'
  have hRZl := RZ_ne_of x _ (fun l => ArithmeticFunction.vonMangoldt l) l (left_ne_zero_of_mul hne2)
  have hcd := coprime_of_RZ _ _ hM hZ d hd0 hRZ
  have hcl := coprime_of_RZ _ _ hM hZ l hl0 hRZl
  have hce := coprime_of_muE x fa ν _ _ (right_ne_zero_of_mul hne2)
  have hyd : y / d = l * (y / d / l) := (Nat.mul_div_cancel' hly).symm
  rw [← Nat.mul_div_cancel' hdy, hyd]
  exact Nat.Coprime.mul_left hcd (Nat.Coprime.mul_left hcl hce)

theorem Wmod_cop (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (y : ℕ) (hy : Wmod x fa ν w y ≠ 0) :
    Nat.Coprime y (M0 fa ν) := by
  unfold Wmod at hy
  exact coprime_of_muE x fa ν w y (right_ne_zero_of_mul hy)

/-- `τ_3(y) = ∑_{d ∣ y} τ(d)`. -/
theorem tau3_eq (y : ℕ) : TypeI.tau 3 y = ∑ d ∈ y.divisors, d.divisors.card := by
  unfold TypeI.tau
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [sq, ArithmeticFunction.zeta_mul_apply, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro i hi
  exact ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hi).ne'

theorem card_le_tau3 (y : ℕ) : (y.divisors.card : ℝ) ≤ (TypeI.tau 3 y : ℝ) := by
  rw [tau3_eq]
  have : y.divisors.card ≤ ∑ d ∈ y.divisors, d.divisors.card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro d hd
    exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hd).ne'⟩
  exact_mod_cast this

theorem sum_card_div_eq (y : ℕ) : ∑ d ∈ y.divisors, (y / d).divisors.card = TypeI.tau 3 y := by
  rw [tau3_eq]
  exact Nat.sum_div_divisors y (fun d => d.divisors.card)

theorem log_le_logU (x : ℝ) (hx : 0 < x) (d : ℕ) (hd : 1 ≤ d) (hdU : (d : ℝ) ≤ x ^ (1 / 5 : ℝ)) :
    0 ≤ Real.log d ∧ Real.log d ≤ Real.log x / 5 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Real.log_nonneg hd1, ?_⟩
  have h1 := Real.log_le_log (by linarith) hdU
  rw [Real.log_rpow hx] at h1
  linarith

theorem W1a_abs (x κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ) : |W1a x κ fa ν y| ≤ (y.divisors.card : ℝ) := by
  unfold W1a
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [Nat.cast_one]
  apply abs_mul_le_one _ (abs_muE_le _ _ _ _ _)
  split_ifs
  · exact abs_mul_le_one (abs_mu_le d) (abs_RZ_le _ d)
  · simp

theorem W1_abs (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hx : 0 < x) (hL : 0 ≤ Real.log x) (y : ℕ) :
    |W1 x κ fa ν y| ≤ (y.divisors.card : ℝ) * (Real.log x / 5) := by
  unfold W1
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  rw [abs_mul]
  have hE := abs_muE_le x fa ν (Rough.Zc x κ) (y / d)
  have hL0 : 0 ≤ Real.log x / 5 := by linarith
  have hA : |(if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d * Real.log (d : ℝ)
      else 0)| ≤ Real.log x / 5 := by
    split_ifs with hc
    · have hl := log_le_logU x hx d hd1 hc
      rw [abs_mul, abs_of_nonneg hl.1]
      have h1 := abs_mul_le_one (abs_mu_le d) (abs_RZ_le (Rough.Zc x κ) d)
      have h2 := abs_nonneg (mu d * ArcsMS.RZ (Rough.Zc x κ) d)
      nlinarith
    · simp only [abs_zero]
      exact hL0
  have h3 := abs_nonneg (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d *
    Real.log (d : ℝ) else 0)
  have h4 := abs_nonneg (muE x fa ν (Rough.Zc x κ) (y / d))
  nlinarith

theorem W2_abs (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hx : 0 < x) (hL : 0 ≤ Real.log x) (y : ℕ) :
    |W2 x κ fa ν y| ≤ (TypeI.tau 3 y : ℝ) * (Real.log x / 5) := by
  unfold W2
  rw [← sum_card_div_eq, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul]
  have hA : |(if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0)| ≤ 1 := by
    split_ifs
    · exact abs_mul_le_one (abs_mu_le d) (abs_RZ_le _ d)
    · simp
  have hS : |∑ l ∈ (y / d).divisors,
      (if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l
        else 0) * muE x fa ν (Rough.Zc x κ) (y / d / l)| ≤
      (((y / d).divisors.card : ℕ) : ℝ) * (Real.log x / 5) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    have hl1 : 1 ≤ l := Nat.pos_of_mem_divisors hl
    rw [abs_mul]
    have hE := abs_muE_le x fa ν (Rough.Zc x κ) (y / d / l)
    have hB : |(if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
        ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l else 0)| ≤ Real.log x / 5 := by
      split_ifs with hc
      · have hlg := log_le_logU x hx l hl1 hc
        have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
        have hΛ1 : ArithmeticFunction.vonMangoldt l ≤ Real.log l := ArithmeticFunction.vonMangoldt_le_log
        have hR := RZ_bounds (Rough.Zc x κ) l
        rw [abs_mul, abs_of_nonneg hΛ0, abs_of_nonneg hR.1]
        nlinarith
      · simp only [abs_zero]
        linarith
    have h3 := abs_nonneg (if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
        ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l else 0)
    have h4 := abs_nonneg (muE x fa ν (Rough.Zc x κ) (y / d / l))
    simp only [Nat.cast_one, one_mul]
    nlinarith
  have h5 := abs_nonneg (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0)
  have h6 : 0 ≤ (((y / d).divisors.card : ℕ) : ℝ) * (Real.log x / 5) := by positivity
  calc _ ≤ 1 * ((((y / d).divisors.card : ℕ) : ℝ) * (Real.log x / 5)) :=
        mul_le_mul hA hS (abs_nonneg _) zero_le_one
    _ = _ := by ring

theorem cZ_eq (w : ℝ) :
    Rough.cZ w = ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  unfold Rough.cZ
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have h1 : (p : ℝ) ≠ 0 := by linarith
  rw [one_sub_div h1, inv_div]

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  apply div_nonneg <;> linarith

/-- n110: `Cof2T12K.T12Weights`, from n54 `Cof2Plan.PrimeBounds`. -/
theorem t12Weights (hPB : Cof2Plan.PrimeBounds) : Cof2T12K.T12Weights := by
  obtain ⟨C, hC⟩ := hPB.2
  intro κ fa ν hκ hκ1 hfa hν
  have hM : 0 < M0 fa ν := by
    have h1 : 0 < ν.natAbs := Int.natAbs_pos.mpr hν
    unfold M0
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) h1
  refine ⟨Real.exp (max 3 (max C (((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ))))), ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLT : max 3 (max C (((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ)))) ≤ Real.log x := by
    rw [← Real.log_exp (max 3 (max C (((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ)))))]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hL3 : 3 ≤ Real.log x := le_trans (le_max_left _ _) hLT
  have hLC : C ≤ Real.log x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLT
  have hLM : ((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ)) ≤ Real.log x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLT
  have hL1 : 1 ≤ Real.log x := by linarith
  have hk : 0 < 1 - κ := by linarith
  have hZ : ((M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ := by
    unfold Rough.Zc
    have h2 : (((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ))) ^ (1 - κ) = ((M0 fa ν : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      rw [show 1 / (1 - κ) * (1 - κ) = 1 by field_simp]
      exact Real.rpow_one _
    have h1 : ((M0 fa ν : ℕ) : ℝ) ≤ Real.log x ^ (1 - κ) := by
      rw [← h2]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hLM hk.le
    have h3 : Real.log x ^ (1 - κ) ≤ Real.exp (Real.log x ^ (1 - κ)) := by
      have := Real.add_one_le_exp (Real.log x ^ (1 - κ))
      linarith
    linarith
  have hL3r : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLc : 1 ≤ Real.log x ^ (3 : ℕ) := one_le_pow₀ hL1
  have hL5 : Real.log x / 5 ≤ Real.log x ^ (3 : ℕ) := by
    have := le_self_pow₀ hL1 (show (3 : ℕ) ≠ 0 by norm_num)
    linarith
  have htau0 : ∀ y : ℕ, (0 : ℝ) ≤ (TypeI.tau 3 y : ℝ) := fun y => Nat.cast_nonneg _
  refine ⟨⟨W1a_cop x κ fa ν hM hZ, ?_⟩, ⟨W1_cop x κ fa ν hM hZ, ?_⟩, ⟨W2_cop x κ fa ν hM hZ, ?_⟩, ?_⟩
  · intro y
    rw [hL3r]
    have h1 := W1a_abs x κ fa ν y
    have h2 := card_le_tau3 y
    have h3 := htau0 y
    nlinarith
  · intro y
    rw [hL3r]
    have h1 := W1_abs x κ fa ν hxpos (by linarith) y
    have h2 := card_le_tau3 y
    have h3 := htau0 y
    have h4 : (0 : ℝ) ≤ (y.divisors.card : ℝ) := Nat.cast_nonneg _
    have h5 : 0 ≤ Real.log x / 5 := by linarith
    nlinarith
  · intro y
    rw [hL3r]
    have h1 := W2_abs x κ fa ν hxpos (by linarith) y
    have h3 := htau0 y
    nlinarith
  · intro w hw1 hw2
    refine ⟨Wmod_cop x fa ν w, ?_⟩
    intro y
    rw [hL3r]
    unfold Wmod
    rw [abs_mul, abs_of_nonneg (cZ_nonneg w)]
    have hw3 : 3 ≤ w := le_trans hL3 hw1
    have hwpos : 0 < w := by linarith
    have hcz : Rough.cZ w ≤ C * Real.log w := by rw [cZ_eq]; exact hC w hw3
    have hlw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    have hlw : Real.log w ≤ Real.log x := by
      have h1 : Real.log w ≤ Real.log x ^ (1 - κ) := by
        have := Real.log_le_log hwpos hw2
        rwa [Real.log_exp] at this
      have h2 : Real.log x ^ (1 - κ) ≤ Real.log x := by
        have := Real.rpow_le_rpow_of_exponent_le hL1 (show 1 - κ ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
      linarith
    have hczL : Rough.cZ w ≤ Real.log x ^ (3 : ℕ) := by
      by_cases hC0 : 0 ≤ C
      · have h1 : C * Real.log w ≤ Real.log x * Real.log x := by
          have := mul_le_mul hLC hlw hlw0 (by linarith)
          linarith
        nlinarith
      · push_neg at hC0
        have : C * Real.log w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0.le hlw0
        nlinarith
    by_cases hE : muE x fa ν w y = 0
    · rw [hE, abs_zero, mul_zero]
      exact mul_nonneg (htau0 y) (by positivity)
    · have hE1 := abs_muE_le x fa ν w y
      have hy0 : y ≠ 0 := by
        intro hy
        apply hE
        unfold muE
        rw [if_neg]
        rintro ⟨hP, _⟩
        rw [hy] at hP
        exact not_squarefree_zero hP.1
      have htau1 : (1 : ℝ) ≤ (TypeI.tau 3 y : ℝ) := by
        have h1 := card_le_tau3 y
        have h2 : 1 ≤ y.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hy0⟩
        have h3 : (1 : ℝ) ≤ (y.divisors.card : ℝ) := by exact_mod_cast h2
        linarith
      have h4 := cZ_nonneg w
      have h5 := abs_nonneg (muE x fa ν w y)
      nlinarith

end Cof2T12WT1100
