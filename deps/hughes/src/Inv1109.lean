import Cof2VrB

/-!
# Inv1109: a proof of the frozen `Cof2VrB.InvTotient` (Cofactor2)

`∑_{n ≤ H} 1/φ(n) ≤ e (1 + log H)` for real `H ≥ 1`. Route: `1/φ(n) = (1/n) ∏_{p ∣ n} (1 + 1/(p-1))`;
expand the product over subsets `T` of the primes `≤ ⌊H⌋`; the multiples of `∏ T` contribute at most
`(1 + log H)/∏ T`; then `∑_T ∏_{p ∈ T} 1/(p(p-1)) = ∏_p (1 + 1/(p(p-1))) ≤ exp (∑_{k=2}^{K} 1/(k(k-1))) ≤ e`.
-/

namespace Inv1109

open Finset

/-- `1/φ(n) = (1/n) ∏_{p ∣ n} (1 + 1/(p-1))` for `n ≥ 1`. -/
theorem inv_totient_eq (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) / (n.totient : ℝ) = (1 / (n : ℝ)) * ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hR : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h2 := congrArg (fun k : ℕ => (k : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at h2
    rw [h2]
    congr 1
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hpos : ∀ p ∈ n.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast this
    linarith
  have hprod : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) =
      (∏ p ∈ n.primeFactors, (p : ℝ)) / ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := hpos p hp
    field_simp
    ring
  have hphi : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hQ : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := Finset.prod_pos hpos
  rw [hprod]
  field_simp
  linarith [hR]

/-- The multiples of `d` in `[1, K]`: `∑_{n ≤ K, d ∣ n} 1/n ≤ (1/d) ∑_{m ≤ K} 1/m`. -/
theorem sum_dvd_le (d K : ℕ) (hd : 0 < d) :
    ∑ n ∈ Icc 1 K, (if d ∣ n then (1 : ℝ) / (n : ℝ) else 0) ≤
      (1 / (d : ℝ)) * ∑ m ∈ Icc 1 K, (1 : ℝ) / (m : ℝ) := by
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hsub : (Icc 1 K).filter (fun n => d ∣ n) ⊆ (Icc 1 K).image (fun m => d * m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hn
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    simp only [Finset.mem_Icc]
    refine ⟨hk, le_trans ?_ h2⟩
    exact Nat.le_mul_of_pos_left k hd
  calc ∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n), (1 : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ (Icc 1 K).image (fun m => d * m), (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
        positivity
    _ = ∑ m ∈ Icc 1 K, (1 : ℝ) / ((d * m : ℕ) : ℝ) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hd hab
    _ = ∑ m ∈ Icc 1 K, 1 / (d : ℝ) * (1 / (m : ℝ)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Nat.cast_mul]
        field_simp

/-- `∑_{m ≤ K} 1/m ≤ 1 + log K`. -/
theorem harm_le (K : ℕ) : ∑ m ∈ Icc 1 K, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- Telescoping: `∑_{k=2}^{K} 1/(k(k-1)) = 1 - 1/K` for `K ≥ 1`. -/
theorem tele (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega), ih h0]
      have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [show (m : ℝ) + 1 - 1 = m by ring]
      field_simp
      ring

theorem tele_le (K : ℕ) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; simp
  · rw [tele K h0]
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

/-- For `n ∈ [1, K]`, the subset expansion of `∏_{p ∣ n} (1 + c_p)` is dominated by the sum over subsets `T` of
the primes `≤ K` with `∏ T ∣ n`. -/
theorem expand_le (K n : ℕ) (hn : n ∈ Icc 1 K) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) ≤
      ∑ T ∈ ((Icc 1 K).filter Nat.Prime).powerset,
        (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) := by
  rw [Finset.prod_one_add]
  have hsub : n.primeFactors ⊆ (Icc 1 K).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_Icc] at hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_lt.le, le_trans (Nat.le_of_mem_primeFactors hp) hn.2⟩, hpp⟩
  have hF : ∀ T : Finset ℕ, T ⊆ (Icc 1 K).filter Nat.Prime → 0 ≤ ∏ p ∈ T, (1 / ((p : ℝ) - 1)) := by
    intro T hT
    refine Finset.prod_nonneg (fun p hp => ?_)
    have := (Finset.mem_filter.mp (hT hp)).2.one_lt
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast this
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  calc ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 1))
      = ∑ T ∈ n.primeFactors.powerset,
          (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) := by
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hT' := Finset.mem_powerset.mp hT
        have hdvd : (∏ p ∈ T, p) ∣ n := by
          refine Finset.prod_primes_dvd n (fun a ha => ?_) (fun a ha => ?_)
          · exact (Nat.prime_of_mem_primeFactors (hT' ha)).prime
          · exact Nat.dvd_of_mem_primeFactors (hT' ha)
        simp only [hdvd, ↓reduceIte]
    _ ≤ ∑ T ∈ ((Icc 1 K).filter Nat.Prime).powerset,
          (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hsub) (fun T hT _ => ?_)
        split_ifs
        · exact hF T (Finset.mem_powerset.mp hT)
        · exact le_refl 0

/-- The frozen `Cof2VrB.InvTotient`. -/
theorem invTotient : Cof2VrB.InvTotient := by
  intro H hH
  set K := ⌊H⌋₊ with hKdef
  set P := (Icc 1 K).filter Nat.Prime with hP
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hH)
  have hKH : (K : ℝ) ≤ H := Nat.floor_le (by linarith)
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hlogK : Real.log K ≤ Real.log H := Real.log_le_log hK0 hKH
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  -- positivity facts on primes of `P`
  have hPp : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have := (Finset.mem_filter.mp hp).2.one_lt
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast this
    linarith
  have hPp' : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) := by
    intro p hp; have := hPp p hp; linarith
  set F : Finset ℕ → ℝ := fun T => ∏ p ∈ T, (1 / ((p : ℝ) - 1)) with hFdef
  have hF0 : ∀ T ∈ P.powerset, 0 ≤ F T := by
    intro T hT
    refine Finset.prod_nonneg (fun p hp => ?_)
    have := hPp p (Finset.mem_powerset.mp hT hp)
    positivity
  have hd0 : ∀ T ∈ P.powerset, 0 < ∏ p ∈ T, p := by
    intro T hT
    refine Finset.prod_pos (fun p hp => ?_)
    exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2.pos
  -- Step 1-2: expand and dominate
  have step12 : ∑ n ∈ Icc 1 K, (1 : ℝ) / (n.totient : ℝ) ≤
      ∑ n ∈ Icc 1 K, (1 / (n : ℝ)) * ∑ T ∈ P.powerset, (if (∏ p ∈ T, p) ∣ n then F T else 0) := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn0 : 0 < n := by simp only [Finset.mem_Icc] at hn; omega
    rw [inv_totient_eq n hn0]
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (expand_le K n hn) this
  -- Step 3: swap
  have step3 : ∑ n ∈ Icc 1 K, (1 / (n : ℝ)) * ∑ T ∈ P.powerset, (if (∏ p ∈ T, p) ∣ n then F T else 0) =
      ∑ T ∈ P.powerset, F T * ∑ n ∈ Icc 1 K, (if (∏ p ∈ T, p) ∣ n then (1 : ℝ) / (n : ℝ) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun n _ => ?_))
    split_ifs <;> ring
  -- Step 4: multiples
  have step4 : ∑ T ∈ P.powerset, F T * ∑ n ∈ Icc 1 K, (if (∏ p ∈ T, p) ∣ n then (1 : ℝ) / (n : ℝ) else 0) ≤
      ∑ T ∈ P.powerset, F T * ((1 / ((∏ p ∈ T, p : ℕ) : ℝ)) * (1 + Real.log K)) := by
    refine Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left ?_ (hF0 T hT))
    refine le_trans (sum_dvd_le _ K (hd0 T hT)) ?_
    have : (0 : ℝ) ≤ 1 / ((∏ p ∈ T, p : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (harm_le K) this
  -- Step 5: recombine into an Euler product
  have step5 : ∑ T ∈ P.powerset, F T * ((1 / ((∏ p ∈ T, p : ℕ) : ℝ)) * (1 + Real.log K)) =
      (1 + Real.log K) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hT := Finset.mem_powerset.mp hT
    rw [hFdef]
    simp only
    rw [Nat.cast_prod]
    have hne : ∏ p ∈ T, (p : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hPp' p (hT hp)).ne')
    have key : ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        (∏ p ∈ T, (1 / ((p : ℝ) - 1))) * (1 / ∏ p ∈ T, (p : ℝ)) := by
      rw [one_div (∏ p ∈ T, (p : ℝ)), ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have h1 := (hPp p (hT hp)).ne'
      have h2 := (hPp' p (hT hp)).ne'
      field_simp
    rw [key]
    ring
  -- Step 6: the Euler product is at most `e`
  have step6 : ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Real.exp 1 := by
    calc ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∏ p ∈ P, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have := hPp p hp; have := hPp' p hp; positivity
          · have := Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 1))); linarith
      _ = Real.exp (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr (le_trans ?_ (tele_le K))
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => ?_)
          · intro p hp
            have hpp := Finset.mem_filter.mp hp
            simp only [Finset.mem_Icc] at hpp ⊢
            exact ⟨hpp.2.two_le, hpp.1.2⟩
          · simp only [Finset.mem_Icc] at hk
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            have : (0 : ℝ) < (k : ℝ) := by linarith
            positivity
  calc ∑ n ∈ Icc 1 K, (1 : ℝ) / (n.totient : ℝ)
      ≤ (1 + Real.log K) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← step5]; rw [step3] at step12; exact le_trans step12 step4
    _ ≤ (1 + Real.log H) * Real.exp 1 := by
        refine mul_le_mul (by linarith) step6 ?_ (by linarith)
        refine Finset.prod_nonneg (fun p hp => ?_)
        have := hPp p hp; have := hPp' p hp; positivity
    _ = Real.exp 1 * (1 + Real.log H) := by ring

end Inv1109
