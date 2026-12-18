import CofTIIDefs

/-!
# Blk991: the four `CofTIIBlock` statements, written out, for the n87 bundle

The gate job for n87 cannot import `CofTIIBlock` (no node frozen there is on record), so each statement is
the frozen `def ... : Prop` body copied verbatim as a theorem type; `CkBlk991.lean` checks locally that
each theorem proves the frozen Prop. The proofs are those of Block991.lean (n181).

Imports the frozen `CofTIIBlock` by name; no definition is restated.
`alphaAdm : CofTII.AlphaAdm`, `betaHyp : CofTII.BetaHyp`, `cellFit : CofTII.CellFit`,
`ceilLedger : CofTII.CeilLedger`. Each is proved from nothing (BetaHyp's `RoughIdentity` is a
premise inside the frozen Prop itself).
-/

namespace Blk991

open Dirty EngineEnd ArcsAL Finset CofTII

/-- For `n ≠ 0` the rough part is the product of the prime powers of `n` above `Z`. -/
theorem rPart_eq_prod (Z : ℝ) (n : ℕ) (hn : n ≠ 0) :
    rPart Z n = ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z), p ^ n.factorization p := by
  have hsplit : (∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p) *
      (∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z), p ^ n.factorization p) = n := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hs : 0 < sPart Z n := by
    unfold sPart
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _
  unfold rPart
  apply Nat.div_eq_of_eq_mul_left hs
  rw [mul_comm]
  unfold sPart
  exact hsplit.symm

/-- `R_Z` of the rough part is `1`, for every `n` (for `n = 0` both sides are trivial). -/
theorem RZ_rPart (Z : ℝ) (n : ℕ) : ArcsMS.RZ Z (rPart Z n) = 1 := by
  have key : ∀ q ∈ (rPart Z n).primeFactors, Z < (q : ℝ) := by
    intro q hq
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [rPart] at hq
    · rw [rPart_eq_prod Z n hpos.ne'] at hq
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hqd := (Nat.mem_primeFactors.mp hq).2.1
      obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).mp hqd
      have hpf := Finset.mem_filter.mp hp
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hpf.1).1
      have hqp2 : q ∣ p := hqp.dvd_of_dvd_pow hqp'
      have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp2
      subst hqe
      exact not_le.mp hpf.2
  unfold ArcsMS.RZ
  rw [if_pos key]

/-- `|b_U(d)| ≤ 1`. -/
theorem bU_abs_le (x κ : ℝ) (d : ℕ) : |CofPlan.bU x κ d| ≤ 1 := by
  have hm : |(((ArithmeticFunction.moebius d : ℤ) : ℝ))| ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := d)
    have h' : ((|ArithmeticFunction.moebius d| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
    simpa [Int.cast_abs] using h'
  unfold CofPlan.bU CofPlan.muGt CofPlan.mu ArcsMS.RZ
  split_ifs <;> simp [hm]

theorem alphaAdm :
  ∀ (x κ M : ℝ) (G : ℕ → ℂ), 1 ≤ x → 0 < M → (∀ S, ‖G S‖ ≤ 1) →
    ArcsAL.Adm x κ M (dmask M (aZ x κ G)) ∧ ∀ m : ℤ, ‖dmask M (aZ x κ G) m‖ ≤ 1 := by
  intro x κ M G hx hM hG
  refine ⟨⟨0, M, 2 * M, G, by simp only [abs_zero]; linarith, le_refl M, by linarith, le_refl _,
    hG, ?_⟩, ?_⟩
  · intro m
    simp only [dmask, aZ, Acf, CofPlan.bU, CofPlan.muGt, CofPlan.mu, Rough.Zc, RZ_rPart, mul_one,
      Complex.ofReal_zero, zero_mul, Complex.cpow_zero, one_mul]
    by_cases h1 : M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M
    · by_cases h2 : x ^ (1 / 5 : ℝ) < ((rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℕ) : ℝ)
      · simp only [h1, h2, ↓reduceIte, and_self]
        push_cast; ring
      · simp only [h1, h2, ↓reduceIte, and_self, Complex.ofReal_zero, mul_zero]
    · simp only [h1, ↓reduceIte]
  · intro m
    unfold dmask
    split_ifs with h
    · unfold aZ Acf
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hG (sPart (Rough.Zc x κ) m.toNat)
      have h2 := bU_abs_le x κ (rPart (Rough.Zc x κ) m.toNat)
      calc ‖G (sPart (Rough.Zc x κ) m.toNat)‖ * |CofPlan.bU x κ (rPart (Rough.Zc x κ) m.toNat)|
          ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [norm_zero]; exact zero_le_one

theorem eU_zero (U : ℝ) : CofPlan.eU U 0 = 0 := by
  simp [CofPlan.eU]

theorem betaHyp :
  CofPlan.RoughIdentity →
  ∀ (x κ N Cp : ℝ), 1 < x → 0 < N →
    (∀ k : ℤ, dmask N (bZ x κ (Real.log x ^ Cp)) k ≠ 0 →
      N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N ∧ x ^ (1 / 5 : ℝ) < (k : ℝ) ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Rough.Zc x κ → ¬ (p : ℤ) ∣ k) ∧
    (∀ k : ℤ, ‖dmask N (bZ x κ (Real.log x ^ Cp)) k‖ ≤ Real.log x ^ Cp) := by
  intro hRI x κ N Cp hx hN
  obtain ⟨_, hRI2, hRI3⟩ := hRI
  have hL : 0 < Real.log x := Real.log_pos hx
  have hLp : 0 < Real.log x ^ Cp := Real.rpow_pos_of_pos hL Cp
  constructor
  · intro k hk
    unfold dmask at hk
    split_ifs at hk with hmask
    · have hkpos : (0:ℤ) < k := by
        have : (0:ℝ) < (k:ℝ) := lt_trans hN hmask.1
        exact_mod_cast this
      have hkn : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hkpos.le
      have hk1 : 1 ≤ k.toNat := by
        have h' : (0:ℤ) < ((k.toNat : ℕ) : ℤ) := by rw [hkn]; exact hkpos
        exact_mod_cast h'
      have hkR : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkn
      unfold bZ Bcf at hk
      split_ifs at hk with htau
      · have hk' : CofPlan.eR x κ k.toNat ≠ 0 := fun h => hk (by rw [h]; simp)
        unfold CofPlan.eR at hk'
        have he : CofPlan.eU (x ^ (1 / 5 : ℝ)) k.toNat ≠ 0 := left_ne_zero_of_mul hk'
        have hr : ArcsMS.RZ (Rough.Zc x κ) k.toNat ≠ 0 := right_ne_zero_of_mul hk'
        refine ⟨hmask.1, hmask.2, ?_, ?_⟩
        · by_contra hle
          push_neg at hle
          have h2 : ((k.toNat : ℕ) : ℝ) ≤ x ^ (1 / 5 : ℝ) := by rw [hkR]; exact hle
          exact he (hRI2 _ _ hk1 h2)
        · intro p hp hpZ hdvd
          have hpk : p ∣ k.toNat := by
            have h' : (p : ℤ) ∣ ((k.toNat : ℕ) : ℤ) := by rw [hkn]; exact hdvd
            exact_mod_cast h'
          have hmem : p ∈ k.toNat.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩
          have hnot : ¬ ∀ q ∈ k.toNat.primeFactors, Rough.Zc x κ < (q : ℝ) := by
            intro hall
            have := hall p hmem
            linarith
          apply hr
          unfold ArcsMS.RZ
          rw [if_neg hnot]
      · exact absurd rfl hk
    · exact absurd rfl hk
  · intro k
    unfold dmask
    split_ifs with hmask
    · unfold bZ Bcf
      split_ifs with htau
      · rw [Complex.norm_real, Real.norm_eq_abs]
        unfold CofPlan.eR
        rw [abs_mul]
        rcases Nat.eq_zero_or_pos k.toNat with h0 | hpos
        · rw [h0, eU_zero]
          simp only [abs_zero, zero_mul]
          exact hLp.le
        · have h3 := hRI3 (x ^ (1 / 5 : ℝ)) k.toNat (by omega)
          have hRZ : |ArcsMS.RZ (Rough.Zc x κ) k.toNat| ≤ 1 := by
            unfold ArcsMS.RZ; split_ifs <;> simp
          calc |CofPlan.eU (x ^ (1 / 5 : ℝ)) k.toNat| * |ArcsMS.RZ (Rough.Zc x κ) k.toNat|
              ≤ ((k.toNat.divisors.card : ℕ) : ℝ) * 1 :=
                mul_le_mul h3 hRZ (abs_nonneg _) (Nat.cast_nonneg _)
            _ = ((k.toNat.divisors.card : ℕ) : ℝ) := mul_one _
            _ ≤ Real.log x ^ Cp := htau
      · rw [norm_zero]; exact hLp.le
    · rw [norm_zero]; exact hLp.le

/-- Intersecting an admissible `α` with an interval `(a, b]`, `a ≤ 2M`, keeps it admissible. -/
theorem cell_adm (x κ M a b : ℝ) (α : ℤ → ℂ) (haM : a ≤ 2 * M) (hA : ArcsAL.Adm x κ M α) :
    ArcsAL.Adm x κ M (fun m => if a < (m : ℝ) ∧ (m : ℝ) ≤ b then α m else 0) := by
  obtain ⟨v, M1, M2, g0, hv, hM1, hM12, hM2, hg0, hα⟩ := hA
  refine ⟨v, max M1 a, max (max M1 a) (min M2 b), g0, hv, le_trans hM1 (le_max_left _ _),
    le_max_left _ _, max_le (max_le (le_trans hM12 hM2) haM) (le_trans (min_le_left _ _) hM2),
    hg0, ?_⟩
  intro m
  show (if a < (m : ℝ) ∧ (m : ℝ) ≤ b then α m else 0) = _
  rw [hα m]
  have hiff : ((a < (m : ℝ) ∧ (m : ℝ) ≤ b) ∧ (M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2)) ↔
      (max M1 a < (m : ℝ) ∧ (m : ℝ) ≤ max (max M1 a) (min M2 b)) := by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨max_lt h3 h1, le_trans (le_min h4 h2) (le_max_right _ _)⟩
    · rintro ⟨h1, h2⟩
      have h1a : M1 < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1
      have h1b : a < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) h1
      have h2' : (m : ℝ) ≤ min M2 b := by
        rcases le_max_iff.mp h2 with h | h
        · exact absurd h (not_le.mpr h1)
        · exact h
      exact ⟨⟨h1b, le_trans h2' (min_le_right _ _)⟩, h1a, le_trans h2' (min_le_left _ _)⟩
  by_cases hc : (max M1 a < (m : ℝ) ∧ (m : ℝ) ≤ max (max M1 a) (min M2 b))
  · obtain ⟨h12, h3⟩ := hiff.mpr hc
    rw [if_pos h12, if_pos h3, if_pos hc]
  · rw [if_neg hc]
    by_cases h12 : (a < (m : ℝ) ∧ (m : ℝ) ≤ b)
    · have h3n : ¬ (M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2) := fun h3 => hc (hiff.mp (And.intro h12 h3))
      rw [if_pos h12, if_neg h3n]
    · rw [if_neg h12]

theorem cellFit :
  ∀ (x κ M N T Cp : ℝ) (J j : ℕ) (α β : ℤ → ℂ),
    0 < M → 1 ≤ J → j < J → ArcsAL.Adm x κ M α →
    (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Rough.Zc x κ → ¬ (p : ℤ) ∣ k) →
    (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ Cp) →
    ArcsAL.Adm x κ M (CofPlan.cellA M J j α) ∧
    (∀ k : ℤ, CofPlan.cellB M T J j β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Rough.Zc x κ → ¬ (p : ℤ) ∣ k) ∧
    (∀ k : ℤ, ‖CofPlan.cellB M T J j β k‖ ≤ Real.log x ^ Cp) := by
  intro x κ M N T Cp J j α β hM hJ hj hA hβs hβb
  have hLp : 0 ≤ Real.log x ^ Cp := le_trans (norm_nonneg _) (hβb 0)
  have haM : CofPlan.cellLo M J j ≤ 2 * M := by
    unfold CofPlan.cellLo
    have hJpos : (0:ℝ) < (J:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hJ)
    have hjJ : (j:ℝ) ≤ (J:ℝ) := by exact_mod_cast hj.le
    have h1 : (j:ℝ) * M / (J:ℝ) ≤ M := by
      rw [div_le_iff₀ hJpos]
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact cell_adm x κ M (CofPlan.cellLo M J j) (CofPlan.cellLo M J (j + 1)) α haM hA
  · intro k hk
    unfold CofPlan.cellB at hk
    split_ifs at hk with h
    · exact hβs k hk
    · exact absurd rfl hk
  · intro k
    unfold CofPlan.cellB
    split_ifs with h
    · exact hβb k
    · rw [norm_zero]; exact hLp

theorem ceilLedger :
  ∀ (A L Ct Cc Ch Hf : ℝ) (r : ℕ),
    0 < A → 1 ≤ L → 0 ≤ Ct → 0 ≤ Cc → 0 ≤ Ch → 0 ≤ Hf →
    (r : ℝ) ≤ Hf ^ 2 * L ^ (2 : ℕ) →
    1 ≤ ⌈L ^ (2 * A + 20)⌉₊ ∧ (⌈L ^ (2 * A + 20)⌉₊ : ℝ) ≤ 2 * L ^ (2 * A + 20) ∧
      Ct * L ^ (7 - (A + 8)) + (r : ℝ) * Cc * L ^ (A + 8 + 8 - (2 * A + 20)) +
          (r : ℝ) * (⌈L ^ (2 * A + 20)⌉₊ : ℝ) * Ch * L ^ (-(3 * A + 24)) ≤
        (Ct + Hf ^ 2 * Cc + 2 * Hf ^ 2 * Ch) * L ^ (-A) := by
  intro A L Ct Cc Ch Hf r hA hL hCt hCc hCh hHf hr
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hLB : 1 ≤ L ^ (2 * A + 20) := Real.one_le_rpow hL (by linarith)
  have hceil1 : 1 ≤ ⌈L ^ (2 * A + 20)⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hceil2 : (⌈L ^ (2 * A + 20)⌉₊ : ℝ) ≤ 2 * L ^ (2 * A + 20) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ (2 * A + 20) by linarith)
    linarith
  refine ⟨hceil1, hceil2, ?_⟩
  have hHf2 : 0 ≤ Hf ^ 2 := sq_nonneg Hf
  have hL2 : L ^ (2:ℕ) = L ^ (2:ℝ) := (Real.rpow_two L).symm
  have h1 : Ct * L ^ (7 - (A + 8)) ≤ Ct * L ^ (-A) := by
    apply mul_le_mul_of_nonneg_left _ hCt
    apply Real.rpow_le_rpow_of_exponent_le hL
    linarith
  have h2 : (r:ℝ) * Cc * L ^ (A + 8 + 8 - (2 * A + 20)) ≤ Hf ^ 2 * Cc * L ^ (-A) := by
    have hnn : 0 ≤ L ^ (A + 8 + 8 - (2 * A + 20)) := (Real.rpow_pos_of_pos hL0 _).le
    have hpow : L ^ (2:ℕ) * L ^ (A + 8 + 8 - (2 * A + 20)) ≤ L ^ (-A) := by
      rw [hL2, ← Real.rpow_add hL0]
      apply Real.rpow_le_rpow_of_exponent_le hL
      linarith
    calc (r:ℝ) * Cc * L ^ (A + 8 + 8 - (2 * A + 20))
        ≤ (Hf ^ 2 * L ^ (2:ℕ)) * Cc * L ^ (A + 8 + 8 - (2 * A + 20)) := by
          apply mul_le_mul_of_nonneg_right _ hnn
          exact mul_le_mul_of_nonneg_right hr hCc
      _ = Hf ^ 2 * Cc * (L ^ (2:ℕ) * L ^ (A + 8 + 8 - (2 * A + 20))) := by ring
      _ ≤ Hf ^ 2 * Cc * L ^ (-A) := by
          apply mul_le_mul_of_nonneg_left hpow
          exact mul_nonneg hHf2 hCc
  have h3 : (r:ℝ) * (⌈L ^ (2 * A + 20)⌉₊ : ℝ) * Ch * L ^ (-(3 * A + 24)) ≤
      2 * Hf ^ 2 * Ch * L ^ (-A) := by
    have hnn : 0 ≤ L ^ (-(3 * A + 24)) := (Real.rpow_pos_of_pos hL0 _).le
    have hc0 : (0:ℝ) ≤ (⌈L ^ (2 * A + 20)⌉₊ : ℝ) := Nat.cast_nonneg _
    have hHL : 0 ≤ Hf ^ 2 * L ^ (2:ℕ) := mul_nonneg hHf2 (pow_nonneg hL0.le 2)
    have hpow : L ^ (2:ℕ) * L ^ (2 * A + 20) * L ^ (-(3 * A + 24)) ≤ L ^ (-A) := by
      rw [hL2, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      apply Real.rpow_le_rpow_of_exponent_le hL
      linarith
    calc (r:ℝ) * (⌈L ^ (2 * A + 20)⌉₊ : ℝ) * Ch * L ^ (-(3 * A + 24))
        ≤ (Hf ^ 2 * L ^ (2:ℕ)) * (2 * L ^ (2 * A + 20)) * Ch * L ^ (-(3 * A + 24)) := by
          apply mul_le_mul_of_nonneg_right _ hnn
          apply mul_le_mul_of_nonneg_right _ hCh
          exact mul_le_mul hr hceil2 hc0 hHL
      _ = 2 * Hf ^ 2 * Ch * (L ^ (2:ℕ) * L ^ (2 * A + 20) * L ^ (-(3 * A + 24))) := by ring
      _ ≤ 2 * Hf ^ 2 * Ch * L ^ (-A) := by
          apply mul_le_mul_of_nonneg_left hpow
          exact mul_nonneg (mul_nonneg (by norm_num) hHf2) hCh
  have e : (Ct + Hf ^ 2 * Cc + 2 * Hf ^ 2 * Ch) * L ^ (-A) =
      Ct * L ^ (-A) + Hf ^ 2 * Cc * L ^ (-A) + 2 * Hf ^ 2 * Ch * L ^ (-A) := by ring
  rw [e]
  linarith

end Blk991
