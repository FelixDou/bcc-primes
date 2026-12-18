import RoughPlan
import MertensV3TransferDefs
import MertensCorrectionBoundDefs

/-!
# `RoughPlan.PrimeBounds` (node n28) from the Mertens statements

Proved from the frozen statements `MertensV3.First` (n19), `MertensV3.PartialSummation` (n24) and
`MertensV3.CorrectionBound` (n23), in this order (gate: `--uses n19 --uses n24 --uses n23`), used
only through those statements.

For real `y ≥ 3` put `m = ⌊y⌋₊ ≥ 3` and `P = (Icc 1 m).filter Nat.Prime = Nat.primesLE m`.
* (c) `∑_{p ∈ P} log p / p = primeLogSum y`, so `First` gives `|· - log y| ≤ C₁`.
* (a) With `w = log 2` and `c = log y / log 2 ≥ 1`: `exp (c w) = y` and `exp w = 2`, so
 `Band.Vsum c w = ∑_{p ∈ P, p > 2} 1/p`, and `PartialSummation` applied to `First` gives
 `∑_{p ∈ P} 1/p = 1/2 + Vsum c w ≤ 1/2 + log log y - log log 2 + C₂ / log 2 = log log y + Ca`.
* (b) `(1 - 1/p)⁻¹ = 1/(p-1) + 1 ≤ exp (1/(p-1))` and `1/(p-1) = 1/p + 1/(p(p-1))`, while
 `1/(p(p-1)) ≤ (log p / (p(p-1))) / log 2`, so `∑_{p ∈ P} 1/(p(p-1)) ≤ primeCorrection m / log 2 ≤ 2 / log 2`
 (`CorrectionBound`). Hence `∏_{p ∈ P} (1 - 1/p)⁻¹ ≤ exp (log log y + Ca + 2 / log 2) = log y · Cb`.
* (d) `∑_{n ≤ m} Λ(n)/n = ∑_{p ∈ P} log p / p + ∑_{n ≤ m, n not prime} Λ(n)/n`. The second sum is `≥ 0`, and
 (`nonprime_le`) the non-prime `n ≤ m` with `Λ(n) ≠ 0` are the `p^k` with `p ∈ P`, `2 ≤ k ≤ m`, so it is at most
 `∑_{p ∈ P} log p ∑_{2 ≤ k ≤ m} p^{-k} ≤ ∑_{p ∈ P} log p / (p(p-1)) = primeCorrection m ≤ 2`.
The constant is `C = |Ca| + Cb + C₁ + 2`.
-/

namespace P925

open Finset

/-- The non-prime part of `∑_{n ≤ m} Λ(n)/n` is at most `primeCorrection m`. -/
theorem nonprime_le (m : ℕ) :
    ∑ n ∈ (Icc 1 m).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
      MertensV3.primeCorrection m := by
  have hf0 : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  -- `D` indexes the prime powers `p ^ k` with `p ≤ m` prime and `2 ≤ k ≤ m`.
  let D : Finset (ℕ × ℕ) := Nat.primesLE m ×ˢ Ico 2 (m + 1)
  let φ : ℕ × ℕ → ℕ := fun x => x.1 ^ x.2
  let T := (Icc 1 m).filter (fun n => ¬ n.Prime)
  -- Step 1: the terms of `T` outside the image of `φ` vanish.
  have h1 : ∑ n ∈ T ∩ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) =
      ∑ n ∈ T, ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hnT hn
    by_contra hne
    apply hn
    refine Finset.mem_inter.mpr ⟨hnT, ?_⟩
    have hpp : IsPrimePow n := by
      by_contra hnp
      apply hne
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right_iff.mpr (fun h => absurd h hnp), zero_div]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hnT' := Finset.mem_filter.mp hnT
    rw [Finset.mem_Icc] at hnT'
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hnT'.2 (by simpa using hp)
    have hk2 : 2 ≤ k := by omega
    have hpk : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have hkp : k < p ^ k :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le k)
    refine Finset.mem_image.mpr ⟨(p, k), ?_, rfl⟩
    rw [Finset.mem_product, Nat.mem_primesLE, Finset.mem_Ico]
    exact ⟨⟨by omega, hp⟩, hk2, by omega⟩
  -- Step 2: enlarge to the image of `φ`.
  have h2 : ∑ n ∈ T ∩ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
      ∑ n ∈ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun n _ _ => hf0 n)
  -- Step 3: a sum over an image is at most the sum over the domain (nonnegative terms).
  have h3 : ∑ n ∈ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
      ∑ x ∈ D, ArithmeticFunction.vonMangoldt (φ x) / ((φ x : ℕ) : ℝ) :=
    Finset.sum_image_le_of_nonneg (fun n _ => hf0 n)
  -- Step 4: regroup by the prime and sum the geometric series.
  have h4 : ∑ x ∈ D, ArithmeticFunction.vonMangoldt (φ x) / ((φ x : ℕ) : ℝ) ≤
      MertensV3.primeCorrection m := by
    rw [Finset.sum_product]
    unfold MertensV3.primeCorrection
    apply Finset.sum_le_sum
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hterm : ∀ k ∈ Ico 2 (m + 1),
        ArithmeticFunction.vonMangoldt (φ (p, k)) / ((φ (p, k) : ℕ) : ℝ) =
          Real.log p * ((p : ℝ)⁻¹) ^ k := by
      intro k hk
      have hk0 : k ≠ 0 := by
        rw [Finset.mem_Ico] at hk
        omega
      show ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ) = Real.log p * ((p : ℝ)⁻¹) ^ k
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime hpp,
        Nat.cast_pow, inv_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
    have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom : ∑ k ∈ Ico 2 (m + 1), ((p : ℝ)⁻¹) ^ k ≤ ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) :=
      geom_sum_Ico_le_of_lt_one hq0 hq1
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < p := by linarith
      linarith
    have hval : ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp0' : (p : ℝ) ≠ 0 := hp0.ne'
      field_simp
    calc Real.log p * ∑ k ∈ Ico 2 (m + 1), ((p : ℝ)⁻¹) ^ k
        ≤ Real.log p * (((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hgeom hlog
      _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [hval, mul_one_div]
  calc ∑ n ∈ (Icc 1 m).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n / (n : ℝ)
      = ∑ n ∈ T ∩ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) := h1.symm
    _ ≤ _ := h2.trans (h3.trans h4)

/-- `RoughPlan.PrimeBounds` from `MertensV3.First` (n19), `MertensV3.PartialSummation` (n24) and
`MertensV3.CorrectionBound` (n23). -/
theorem primeBounds_of (hF : MertensV3.First) (hP : MertensV3.PartialSummation)
    (hB : MertensV3.CorrectionBound) : RoughPlan.PrimeBounds := by
  obtain ⟨C₂, hC₂, hband⟩ := hP.2.2 hF
  obtain ⟨_, C₁, hC₁, hfirst⟩ := hF
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Ca : ℝ := 1 / 2 - Real.log (Real.log 2) + C₂ / Real.log 2 with hCa
  set Cb : ℝ := Real.exp (Ca + 2 / Real.log 2) with hCb
  have hCb0 : 0 ≤ Cb := (Real.exp_pos _).le
  refine ⟨|Ca| + Cb + C₁ + 2, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  set m := ⌊y⌋₊ with hm
  have hm3 : 3 ≤ m := Nat.le_floor (by exact_mod_cast hy)
  have hPeq : (Icc 1 m).filter Nat.Prime = Nat.primesLE m := (Nat.primesLE_eq_filter_Icc_one m).symm
  -- (c)
  have hc : |∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log p / (p : ℝ) - Real.log y| ≤ C₁ := by
    have h := hfirst y (by linarith)
    unfold MertensV3.primeLogSum at h
    rw [hPeq]
    exact h
  -- (a)
  have ha : ∑ p ∈ (Icc 1 m).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + Ca := by
    set c : ℝ := Real.log y / Real.log 2 with hc_def
    have hc1 : 1 ≤ c := by
      rw [hc_def, one_le_div hl2]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hb := hband c hc1 (Real.log 2) le_rfl
    have hcw : c * Real.log 2 = Real.log y := div_mul_cancel₀ _ hl2.ne'
    have hV : Band.Vsum c (Real.log 2) =
        ∑ p ∈ (range (m + 1)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)), (1 : ℝ) / p := by
      unfold Band.Vsum
      rw [hcw, Real.exp_log hy0, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hsplit : (Icc 1 m).filter Nat.Prime =
        insert 2 ((range (m + 1)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hpm⟩, hp⟩
        by_cases h2 : p = 2
        · exact Or.inl h2
        · right
          have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
          exact ⟨by omega, hp, by exact_mod_cast this⟩
      · rintro (rfl | ⟨hpm, hp, _⟩)
        · exact ⟨⟨by norm_num, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨hp.one_le, by omega⟩, hp⟩
    have h2notin : (2 : ℕ) ∉ (range (m + 1)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)) := by
      simp
    have hlogc : Real.log c = Real.log (Real.log y) - Real.log (Real.log 2) :=
      Real.log_div hlogy.ne' hl2.ne'
    rw [hsplit, Finset.sum_insert h2notin, ← hV]
    have hb' := (abs_le.mp hb).2
    have h12 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h12]
    rw [hCa]
    linarith
  -- (b)
  have hrecip : ∑ p ∈ (Icc 1 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      2 / Real.log 2 := by
    have hle : ∀ p ∈ (Icc 1 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hpp1 : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hlog2p : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
      rw [div_div, div_le_div_iff₀ hpp1 (by positivity)]
      have := mul_le_mul_of_nonneg_left hlog2p hpp1.le
      linarith
    calc ∑ p ∈ (Icc 1 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 :=
          Finset.sum_le_sum hle
      _ = MertensV3.primeCorrection m / Real.log 2 := by
          rw [← Finset.sum_div, hPeq]
          rfl
      _ ≤ 2 / Real.log 2 := div_le_div_of_nonneg_right (hB.2 m).2 hl2.le
  have hb : ∏ p ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤ Cb * Real.log y := by
    have hfac : ∀ p ∈ (Icc 1 m).filter Nat.Prime,
        (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < p := by linarith
        linarith
      have heq : (1 - 1 / (p : ℝ))⁻¹ = (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) + 1 := by
        field_simp
        ring
      rw [heq]
      exact Real.add_one_le_exp _
    have hnn : ∀ p ∈ (Icc 1 m).filter Nat.Prime, 0 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    calc ∏ p ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹
        ≤ ∏ p ∈ (Icc 1 m).filter Nat.Prime,
            Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.prod_le_prod₀ hnn hfac
      _ = Real.exp (∑ p ∈ (Icc 1 m).filter Nat.Prime,
            (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.log (Real.log y) + (Ca + 2 / Real.log 2)) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_add_distrib]
          linarith
      _ = Cb * Real.log y := by
          rw [Real.exp_add, Real.exp_log hlogy, hCb, mul_comm]
  -- (d)
  have hd : |∑ n ∈ Icc 1 m, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log y| ≤ C₁ + 2 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Icc 1 m) Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt n / (n : ℝ))).symm
    have hprime : ∑ n ∈ (Icc 1 m).filter Nat.Prime, ArithmeticFunction.vonMangoldt n / (n : ℝ) =
        ∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log p / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    have hnp0 : 0 ≤ ∑ n ∈ (Icc 1 m).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
      Finset.sum_nonneg (fun n _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
    have hnp2 : ∑ n ∈ (Icc 1 m).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ 2 := (nonprime_le m).trans (hB.2 m).2
    have hc' := abs_le.mp hc
    rw [hsplit, hprime]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := le_abs_self Ca
    linarith
  · have hCbC : Cb ≤ |Ca| + Cb + C₁ + 2 := by
      have := abs_nonneg Ca
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_right hCbC hlogy.le)
  · have := abs_nonneg Ca
    linarith
  · have := abs_nonneg Ca
    linarith

end P925
