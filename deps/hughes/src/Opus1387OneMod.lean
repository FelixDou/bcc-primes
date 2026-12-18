import SqTwistPlan

/-!
# `SqTwistPlan.OneModFour` (node n36 of SqTwist) from `Chi4Lam` (n35) and `MertensLam` (n20)

For `y ≥ 2` and `N = ⌊y⌋₊`, put `S = ∑_{n ≤ N} Λ(n)/n`, `T = ∑_{n ≤ N} χ₄(n) Λ(n)/n` and
`P(n) = log n / n` if `n` is a prime `≡ 1 (mod 4)`, else `0`. Pointwise,
`r(n) = (Λ(n)/n + χ₄(n) Λ(n)/n)/2 − P(n)` satisfies `0 ≤ r(n) ≤ [n = 2] (log 2)/4 + [n not prime] Λ(n)/n`
(for a prime `p`: `r(2) = (log 2)/4`, `r(p) = 0` for `p ≡ 1, 3 (mod 4)`; for a non-prime `n`,
`r(n) = ((1 + χ₄(n))/2) Λ(n)/n ∈ [0, Λ(n)/n]`). The non-prime part of `∑ Λ(n)/n` is bounded by a constant `E`
(Mathlib's `summable_residueClass_non_primes_div` at modulus `1`). Hence, with `R = ∑_{n ≤ N} r(n) ∈ [0, (log 2)/4 + E]`,
`∑_{p ≤ y, p ≡ 1 (4)} log p / p − (1/2) log y = (S − log y)/2 + T/2 − R`, of absolute value at most
`C₂₀/2 + C₃₅/2 + (log 2)/4 + E`.
-/

namespace Opus1387F

open Finset ArithmeticFunction

/-- The values of `χ₄`, cast to `ℝ`, lie in `[-1, 1]`. -/
lemma chi_bounds (n : ℕ) : -1 ≤ ((ZMod.χ₄ n : ℤ) : ℝ) ∧ ((ZMod.χ₄ n : ℤ) : ℝ) ≤ 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

/-- The non-prime part of `∑ Λ(n)/n` is bounded, uniformly over finite sets. -/
lemma tail_bound : ∃ E : ℝ, 0 ≤ E ∧ ∀ s : Finset ℕ,
    ∑ n ∈ s, (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) ≤ E := by
  have hsum := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) 0
  have heq : (fun n : ℕ => (if n.Prime then 0 else vonMangoldt.residueClass (0 : ZMod 1) n) / (n : ℝ)) =
      fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) := by
    funext n
    have hmem : n ∈ {m : ℕ | (m : ZMod 1) = 0} := Subsingleton.elim _ _
    have h1 : vonMangoldt.residueClass (0 : ZMod 1) n = vonMangoldt n :=
      Set.indicator_of_mem hmem _
    rw [h1]
  rw [heq] at hsum
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) := by
    intro n
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg
  refine ⟨∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) / (n : ℝ), tsum_nonneg hnn, fun s => ?_⟩
  exact hsum.sum_le_tsum s (fun n _ => hnn n)

/-- The summand of the target sum, extended by zero. -/
noncomputable def P (n : ℕ) : ℝ := if n.Prime ∧ n % 4 = 1 then Real.log n / (n : ℝ) else 0

/-- The pointwise comparison. -/
lemma pointwise (n : ℕ) :
    0 ≤ (vonMangoldt n / (n : ℝ) + ((ZMod.χ₄ n : ℤ) : ℝ) * vonMangoldt n / (n : ℝ)) / 2 - P n ∧
    (vonMangoldt n / (n : ℝ) + ((ZMod.χ₄ n : ℤ) : ℝ) * vonMangoldt n / (n : ℝ)) / 2 - P n ≤
      (if n = 2 then Real.log 2 / 4 else 0) + (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hp : n.Prime
  · rw [vonMangoldt_apply_prime hp]
    rcases hp.eq_two_or_odd' with h2 | hodd
    · subst h2
      have hc : ((ZMod.χ₄ ((2 : ℕ) : ZMod 4) : ℤ) : ℝ) = 0 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num
      have hP : P 2 = 0 := by simp [P]
      rw [hc, hP]
      simp only [if_pos Nat.prime_two]
      push_cast
      constructor <;> linarith
    · have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd
      have hne : n ≠ 2 := by omega
      have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases h4 with h4 | h4
      · have hc : ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) = 1 := by
          rw [ZMod.χ₄_nat_one_mod_four h4]; norm_num
        have hP : P n = Real.log n / (n : ℝ) := by simp [P, hp, h4]
        rw [hc, hP, if_neg hne, if_pos hp]
        constructor
        · ring_nf; exact le_rfl
        · ring_nf; exact le_rfl
      · have hc : ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) = -1 := by
          rw [ZMod.χ₄_nat_three_mod_four h4]; norm_num
        have hP : P n = 0 := by
          simp only [P]
          rw [if_neg]
          omega
        rw [hc, hP, if_neg hne, if_pos hp]
        constructor
        · ring_nf; exact le_rfl
        · ring_nf; exact le_rfl
  · have hP : P n = 0 := by simp [P, hp]
    have hne : n ≠ 2 := by rintro rfl; exact hp Nat.prime_two
    rw [hP, if_neg hne, if_neg hp]
    have hL : 0 ≤ vonMangoldt n / (n : ℝ) := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
    obtain ⟨hc1, hc2⟩ := chi_bounds n
    have e : ((ZMod.χ₄ n : ℤ) : ℝ) * vonMangoldt n / (n : ℝ) =
        ((ZMod.χ₄ n : ℤ) : ℝ) * (vonMangoldt n / (n : ℝ)) := mul_div_assoc _ _ _
    rw [e]
    set L := vonMangoldt n / (n : ℝ)
    set c := ((ZMod.χ₄ n : ℤ) : ℝ)
    constructor
    · nlinarith
    · nlinarith

/-- The frozen statement `OneModFour`, from `Chi4Lam` (n35) and `MertensLam` (n20). -/
theorem oneModFour (h35 : SqTwistPlan.Chi4Lam) (h20 : SqTwistPlan.MertensLam) :
    SqTwistPlan.OneModFour := by
  obtain ⟨C35, hC35, hT⟩ := h35
  obtain ⟨C20, hC20, hS⟩ := h20
  obtain ⟨E, hE, hEs⟩ := tail_bound
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C20 / 2 + C35 / 2 + Real.log 2 / 4 + E, by linarith, fun y hy => ?_⟩
  have hN2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  set N := ⌊y⌋₊ with hN
  have hSy := hS y (by linarith)
  have hTN := hT N
  -- the target sum as a sum of `P`
  have hF : ∑ p ∈ (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1), Real.log p / (p : ℝ) =
      ∑ n ∈ Icc 1 N, P n := by
    rw [Finset.sum_filter]
    rfl
  rw [hF]
  set S := ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) with hSdef
  set T := ∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * vonMangoldt n / (n : ℝ) with hTdef
  set R := ∑ n ∈ Icc 1 N,
    ((vonMangoldt n / (n : ℝ) + ((ZMod.χ₄ n : ℤ) : ℝ) * vonMangoldt n / (n : ℝ)) / 2 - P n) with hRdef
  have hRid : R = (S + T) / 2 - ∑ n ∈ Icc 1 N, P n := by
    rw [hRdef, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun n _ => (pointwise n).1)
  have hR1 : R ≤ Real.log 2 / 4 + E := by
    have h1 : R ≤ ∑ n ∈ Icc 1 N, ((if n = 2 then Real.log 2 / 4 else 0) +
        (if n.Prime then 0 else vonMangoldt n) / (n : ℝ)) :=
      Finset.sum_le_sum (fun n _ => (pointwise n).2)
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ n ∈ Icc 1 N, (if n = 2 then Real.log 2 / 4 else 0) = Real.log 2 / 4 := by
      rw [Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_Icc.2 ⟨by norm_num, hN2⟩)]
    have h3 := hEs (Icc 1 N)
    linarith
  rw [abs_le] at hSy hTN ⊢
  obtain ⟨hS1, hS2⟩ := hSy
  obtain ⟨hT1, hT2⟩ := hTN
  constructor <;> linarith

end Opus1387F
