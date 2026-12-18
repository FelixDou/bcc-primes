import TypeIPieces972

/-! Helper lemmas for `CofTypeI959.Truncation`: the Rankin count of the
exceptional set `{n : E < sPart Z n}` through Mathlib's Euler product over `factoredNumbers`. -/

open Finset ArcsAL

namespace Trunc986

/-- `n ↦ n ^ s`, completely multiplicative on `ℕ`, as a monoid hom into `ℝ`. -/
noncomputable def powHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ s
  map_one' := by simp
  map_mul' m n := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

theorem powHom_apply (s : ℝ) (n : ℕ) : powHom s n = (n : ℝ) ^ s := rfl

/-- Euler-product upper bound: a finite sum of `d ^ t` (`t < 0`) over `s0`-factored `d`. -/
theorem sum_le_euler (t : ℝ) (ht : t < 0) (s0 D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Nat.factoredNumbers s0) :
    ∑ d ∈ D, (d : ℝ) ^ t ≤ ∏ p ∈ s0.filter Nat.Prime, (1 - (p : ℝ) ^ t)⁻¹ := by
  have hlt : ∀ {p : ℕ}, Nat.Prime p → ‖powHom t p‖ < 1 := by
    intro p hp
    rw [powHom_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) ht
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hlt s0).2
  have h' : HasSum ((Nat.factoredNumbers s0).indicator (fun n : ℕ => powHom t n))
      (∏ p ∈ s0 with Nat.Prime p, (1 - powHom t p)⁻¹) :=
    hasSum_subtype_iff_indicator.mp h
  have hle := sum_le_hasSum D
    (fun i _ => Set.indicator_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) t) i) h'
  calc ∑ d ∈ D, (d : ℝ) ^ t
        = ∑ d ∈ D, (Nat.factoredNumbers s0).indicator (fun n : ℕ => powHom t n) d := by
          refine Finset.sum_congr rfl (fun d hd => ?_)
          rw [Set.indicator_of_mem (hD d hd)]
          rfl
    _ ≤ ∏ p ∈ s0 with Nat.Prime p, (1 - powHom t p)⁻¹ := hle
    _ = ∏ p ∈ s0.filter Nat.Prime, (1 - (p : ℝ) ^ t)⁻¹ := rfl

theorem sPart_ne_zero (Z : ℝ) (n : ℕ) : sPart Z n ≠ 0 := by
  unfold sPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem sPart_dvd (Z : ℝ) (n : ℕ) (hn : n ≠ 0) : sPart Z n ∣ n := by
  unfold sPart
  calc ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p
        ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

theorem sPart_mem (Z : ℝ) (n : ℕ) : sPart Z n ∈ Nat.factoredNumbers (Icc 1 ⌊Z⌋₊) := by
  rw [Nat.mem_factoredNumbers']
  intro p hp hdvd
  unfold sPart at hdvd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  rw [Finset.mem_filter] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
  subst hpq'
  rw [Finset.mem_Icc]
  exact ⟨hp.one_lt.le, Nat.le_floor hq.2⟩

/-- Rankin's trick: `#{n ∈ S : E < s(n)} ≤ y E^{-σ} ∏_{p ≤ Z} (1 - p^{-1+σ})^{-1}` for
`S ⊆ (0, y]`, `0 < σ < 1`. -/
theorem rankin (Z E y σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hE : 0 < E) (hy : 0 ≤ y)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊y⌋₊) :
    ((S.filter (fun n => E < (sPart Z n : ℝ))).card : ℝ) ≤
      y * E ^ (-σ) * ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + σ))⁻¹ := by
  -- step A: the indicator is at most `(s/E)^σ`
  have hA : ((S.filter (fun n => E < (sPart Z n : ℝ))).card : ℝ) ≤
      ∑ n ∈ S, ((sPart Z n : ℝ) / E) ^ σ := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    calc ∑ n ∈ S.filter (fun n => E < (sPart Z n : ℝ)), (1 : ℝ)
          ≤ ∑ n ∈ S.filter (fun n => E < (sPart Z n : ℝ)), ((sPart Z n : ℝ) / E) ^ σ := by
            apply Finset.sum_le_sum
            intro n hn
            have h1 := (Finset.mem_filter.mp hn).2
            exact Real.one_le_rpow ((one_le_div hE).mpr h1.le) hσ.le
      _ ≤ ∑ n ∈ S, ((sPart Z n : ℝ) / E) ^ σ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro n _ _
            exact Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hE.le) _
  -- step B: pull out `E^{-σ}`
  have hB : ∑ n ∈ S, ((sPart Z n : ℝ) / E) ^ σ = E ^ (-σ) * ∑ n ∈ S, (sPart Z n : ℝ) ^ σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Real.div_rpow (Nat.cast_nonneg _) hE.le, Real.rpow_neg hE.le, div_eq_mul_inv, mul_comm]
  -- step C: group by the value `d = s(n)`, which divides `n ≤ y`
  have hC : ∑ n ∈ S, (sPart Z n : ℝ) ^ σ ≤
      y * ∑ d ∈ S.image (sPart Z), (d : ℝ) ^ (-1 + σ) := by
    rw [Finset.sum_comp (fun d : ℕ => (d : ℝ) ^ σ) (sPart Z), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by
      obtain ⟨n0, _, hn0⟩ := Finset.mem_image.mp hd
      rw [← hn0]
      exact_mod_cast Nat.pos_of_ne_zero (sPart_ne_zero Z n0)
    have hsub : S.filter (fun n => sPart Z n = d) ⊆ (Ioc 0 ⌊y⌋₊).filter (fun n => d ∣ n) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hS hn.1, ?_⟩
      rw [← hn.2]
      have := (Finset.mem_Ioc.mp (hS hn.1)).1
      exact sPart_dvd Z n (by omega)
    have h2 := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at h2
    have hcard : ((S.filter (fun n => sPart Z n = d)).card : ℝ) ≤ y / (d : ℝ) :=
      calc ((S.filter (fun n => sPart Z n = d)).card : ℝ) ≤ ((⌊y⌋₊ / d : ℕ) : ℝ) := by
            exact_mod_cast h2
        _ ≤ (⌊y⌋₊ : ℝ) / d := Nat.cast_div_le
        _ ≤ y / d := div_le_div_of_nonneg_right (Nat.floor_le hy) hd0.le
    rw [nsmul_eq_mul]
    calc ((S.filter (fun n => sPart Z n = d)).card : ℝ) * (d : ℝ) ^ σ
          ≤ y / (d : ℝ) * (d : ℝ) ^ σ :=
            mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hd0.le _)
      _ = y * (d : ℝ) ^ (-1 + σ) := by
            rw [show (-1 + σ) = σ - 1 by ring, Real.rpow_sub_one hd0.ne']
            ring
  -- step D: the Euler product
  have hD : ∑ d ∈ S.image (sPart Z), (d : ℝ) ^ (-1 + σ) ≤
      ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + σ))⁻¹ := by
    apply sum_le_euler (-1 + σ) (by linarith)
    intro d hd
    obtain ⟨n0, _, hn0⟩ := Finset.mem_image.mp hd
    rw [← hn0]
    exact sPart_mem Z n0
  have hEs : 0 ≤ E ^ (-σ) := Real.rpow_nonneg hE.le _
  calc ((S.filter (fun n => E < (sPart Z n : ℝ))).card : ℝ)
        ≤ E ^ (-σ) * ∑ n ∈ S, (sPart Z n : ℝ) ^ σ := hA.trans hB.le
    _ ≤ E ^ (-σ) * (y * ∑ d ∈ S.image (sPart Z), (d : ℝ) ^ (-1 + σ)) :=
        mul_le_mul_of_nonneg_left hC hEs
    _ ≤ E ^ (-σ) * (y * ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + σ))⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hy) hEs
    _ = y * E ^ (-σ) * ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + σ))⁻¹ := by
        ring

end Trunc986
