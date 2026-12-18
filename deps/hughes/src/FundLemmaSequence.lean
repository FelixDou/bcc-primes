import FundLemmaPlan

/-!
Finite weighted-sequence transfer, assuming exactly the frozen SieveSupport.
No sign assumption on X or on the density g is used.
-/
namespace FundLemmaSequence
open Finset FundLemma FundLemmaPlan
open Classical

lemma sum_indicator (A : Finset ℕ) (a : ℕ → ℝ) (z : ℝ) :
    (∑ m ∈ A, a m * indicator z m) = S A a z := by
  simp only [indicator, S, sum_filter, mul_ite, mul_one, mul_zero]

lemma sum_sieve (beta : ℝ) (lower : Bool) (D z : ℝ) (A : Finset ℕ) (a : ℕ → ℝ) :
    (∑ m ∈ A, a m * sieve beta lower D z m) =
      ∑ d ∈ B beta lower D z, mu d * Ad A a d := by
  simp only [sieve, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  simp only [Ad, sum_filter, mul_sum]
  apply sum_congr rfl
  intro m hm
  by_cases h : d ∣ m <;> simp [h, mul_comm]

lemma abs_mu_le_one (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

lemma remainder_bound (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ)
    (z D : ℝ) (T : Finset ℕ) (hT : T ⊆ lvl z D) :
    |∑ d ∈ T, mu d * (Ad A a d - X * gm g d)| ≤ Rem A a X g z D := by
  calc
    |∑ d ∈ T, mu d * (Ad A a d - X * gm g d)|
        ≤ ∑ d ∈ T, |mu d * (Ad A a d - X * gm g d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ T, |Ad A a d - X * gm g d| := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_mu_le_one d)
    _ ≤ Rem A a X g z D :=
      sum_le_sum_of_subset_of_nonneg hT (fun d _ _ => abs_nonneg _)

lemma sum_decompose (beta : ℝ) (lower : Bool) (D z : ℝ)
    (g : ℕ → ℝ) (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) :
    (∑ d ∈ B beta lower D z, mu d * Ad A a d) =
      X * main beta lower g D z +
        ∑ d ∈ B beta lower D z, mu d * (Ad A a d - X * gm g d) := by
  rw [main, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  ring

theorem sequenceBounds (h : SieveSupport) : SequenceBounds := by
  intro beta z D hb hz hD g A a X ha
  have hlo : (∑ m ∈ A, a m * sieve beta true D z m) ≤
      ∑ m ∈ A, a m * indicator z m := by
    apply sum_le_sum
    intro m hm
    exact mul_le_mul_of_nonneg_left (h.1 beta D z m).1 (ha m hm)
  have hup : (∑ m ∈ A, a m * indicator z m) ≤
      ∑ m ∈ A, a m * sieve beta false D z m := by
    apply sum_le_sum
    intro m hm
    exact mul_le_mul_of_nonneg_left (h.1 beta D z m).2 (ha m hm)
  rw [sum_sieve, sum_indicator, sum_decompose beta true D z g A a X] at hlo
  rw [sum_sieve, sum_indicator, sum_decompose beta false D z g A a X] at hup
  have hlr := remainder_bound A a X g z D (B beta true D z)
    (h.2.2.1 beta D z true hb hz hD)
  have hur := remainder_bound A a X g z D (B beta false D z)
    (h.2.2.1 beta D z false hb hz hD)
  constructor
  · have := (abs_le.mp hlr).1
    linarith
  · have := (abs_le.mp hur).2
    linarith

end FundLemmaSequence
