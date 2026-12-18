import ModuliPlanPatch
import ModuliAuxClassical
import ModuliAuxDimension
import ModuliAuxSieve

namespace ModuliSieveCore
open Finset ModuliPlan

lemma k_pos {κ : ℝ} (hκ : 0 < κ) : 0 < k κ := by
  unfold k
  exact lt_min (by linarith) (by norm_num)

lemma k_lt_one (κ : ℝ) : k κ < 1 := by
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

lemma density_two (h : ℕ) (ν : ℤ) : density h ν 2 = 0 := by
  simp [density]

lemma density_le (h : ℕ) (ν : ℤ) {q : ℕ} (hq : 3 ≤ q) :
    density h ν q ≤ 1 / ((q : ℝ) - 1) := by
  have : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold density
  split_ifs
  · exact div_nonneg (by norm_num) (by linarith)
  · rfl

lemma density_admissible (h : ℕ) (ν : ℤ) {q : ℕ} (hq : q.Prime) :
    0 ≤ density h ν q ∧ density h ν q < 1 := by
  by_cases he : q = 2
  · simp [he, density_two]
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hr : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  unfold density
  split_ifs
  · norm_num
  · constructor
    · exact div_nonneg (by norm_num) (by linarith)
    · exact (div_lt_one (by linarith)).mpr (by linarith)

lemma cW_mul_V (B x : ℝ) (hW : 2 ≤ W B x) (h : ℕ) (ν : ℤ) :
    1 ≤ cW B x * FundLemma.V (density h ν) (z B x) := by
  apply ModuliAux.Lw_one_mul_V_ge_one (W B x) hW (density h ν) (density_two h ν)
  intro q _ hq
  exact density_le h ν hq

lemma cW_nonneg (B x : ℝ) : 0 ≤ cW B x := by
  unfold cW Moduli.Lw
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 := (Finset.mem_filter.mp hp).2.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · split_ifs <;> norm_num

lemma sieveS_ge {Ks : ℝ} (hKs : 1 ≤ Ks) : 11 ≤ sieveS Ks := by
  have := Real.log_nonneg hKs
  unfold sieveS
  linarith

lemma apPower_pos {Ks κ : ℝ} (hKs : 1 ≤ Ks) (hκ : 0 < κ) (B : ℝ) :
    0 < apPower Ks B κ := by
  have hs := sieveS_ge hKs
  have hB : 1 ≤ max B 1 := le_max_right _ _
  unfold apPower
  exact div_pos (by nlinarith) (k_pos hκ)

lemma sieveD_lower {Ks B x : ℝ} (hKs : 1 ≤ Ks) (hz : 2 ≤ (z B x : ℝ)) :
    (z B x : ℝ) ^ (10 : ℝ) ≤ sieveD Ks B x := by
  unfold sieveD
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [sieveS_ge hKs])

lemma sieve_factor {Ks B x : ℝ} (hKs : 1 ≤ Ks) (hz : 2 ≤ (z B x : ℝ)) :
    Real.exp (9 - Real.log (sieveD Ks B x) / Real.log (z B x)) * Ks ^ (10 : ℕ) =
      Real.exp (-2) := by
  have hK : 0 < Ks := by linarith
  have hz0 : 0 < (z B x : ℝ) := by linarith
  have hlz : Real.log (z B x) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  rw [sieveD, Real.log_rpow hz0, mul_div_cancel_right₀ _ hlz]
  have he : Real.exp (10 * Real.log Ks) = Ks ^ (10 : ℕ) := by
    simpa [Real.exp_log hK] using Real.exp_nat_mul (Real.log Ks) 10
  rw [← he, ← Real.exp_add]
  congr 1
  unfold sieveS
  ring

lemma exp_neg_two_lt_half : Real.exp (-2) < (1 / 2 : ℝ) := by
  have ht := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
  rw [Real.exp_neg]
  have hp := Real.exp_pos (2 : ℝ)
  simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
    (by linarith : (2 : ℝ) < Real.exp 2)

lemma lower_half (hLower : FundLemma.Lower) {Ks B x : ℝ}
    (hKs : 1 ≤ Ks) (hz : 2 ≤ (z B x : ℝ)) (g : ℕ → ℝ)
    (hg : ∀ q ∈ FundLemma.primesLT (z B x : ℝ), 0 ≤ g q ∧ g q < 1)
    (hdim : FundLemma.Dim g 1 Ks (z B x))
    (A : Finset ℕ) (weight : ℕ → ℝ) (X0 : ℝ)
    (hw : ∀ n ∈ A, 0 ≤ weight n) (hX : 0 ≤ X0) :
    X0 * FundLemma.V g (z B x) / 2 -
      FundLemma.Rem A weight X0 g (z B x) (sieveD Ks B x) ≤
      FundLemma.S A weight (z B x) := by
  have hD : (z B x : ℝ) ^ (9 * (1 : ℝ) + 1) ≤ sieveD Ks B x := by
    norm_num
    simpa using sieveD_lower hKs hz
  have h := hLower 1 Ks (z B x) (sieveD Ks B x) (by norm_num) hKs hz hD
    g hg hdim A weight X0 hw hX
  have hV : 0 ≤ FundLemma.V g (z B x) := by
    apply Finset.prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (hg p hp).2.le
  have hfac := sieve_factor hKs hz (B := B)
  norm_num only [mul_one] at h
  rw [hfac] at h
  have hc := exp_neg_two_lt_half
  nlinarith [mul_nonneg hX hV]

lemma rough_iff (B x : ℝ) (hW : 0 ≤ W B x) (n : ℕ) (hn : n ≠ 0) :
    (∀ p ∈ n.primeFactors, W B x < (p : ℝ)) ↔
      ∀ p ∈ FundLemma.primesLT (z B x : ℝ), ¬ p ∣ n := by
  constructor
  · intro h p hp hpn
    have hh := (ModuliAux.mem_primesLT_cutoff (W B x) hW p).mp hp
    exact not_lt_of_ge hh.2 (h p (Nat.mem_primeFactors.mpr ⟨hh.1, hpn, hn⟩))
  · intro h p hp
    have hh := Nat.mem_primeFactors.mp hp
    by_contra he
    exact h p ((ModuliAux.mem_primesLT_cutoff (W B x) hW p).mpr
      ⟨hh.1, le_of_not_gt he⟩) hh.2.1

lemma weightedModel_eq (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h a : ℕ)
    (hW : 0 ≤ W B x)
    (hpos : ∀ p ∈ lastPrimes ν N κ x h a, 0 < shifted ν h a p) :
    weightedModel ν N B κ x h a =
      cW B x * FundLemma.S (siftSet ν N κ x h a) (siftWeight ν N κ x h a) (z B x) := by
  classical
  unfold siftSet siftWeight
  rw [ModuliAuxSieve.S_image_fiber, Finset.sum_filter, Finset.mul_sum]
  unfold weightedModel
  apply Finset.sum_congr rfl
  intro p hp
  have hn : (shifted ν h a p).toNat ≠ 0 := by
    have ht := hpos p hp
    omega
  have he := rough_iff B x hW _ hn
  change Moduli.Lw (W B x) (shifted ν h a p).toNat * Real.log (p : ℝ) = _
  have hc : (∏ q ∈ (Icc 1 ⌊W B x⌋₊).filter Nat.Prime,
      (q : ℝ) / ((q : ℝ) - 1)) = cW B x := by simp [cW, Moduli.Lw]
  rw [Moduli.Lw, hc]
  simp only [he]
  split_ifs <;> simp_all

end ModuliSieveCore
