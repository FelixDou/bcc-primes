import Mathlib

/-!
# `m! * e_m(x) ≤ (∑ x)^m` for nonnegative `x` on a finset
-/

namespace PairNorm559

open Finset

/-- `X^(k+1) + (k+1) X^k y ≤ (X+y)^(k+1)` for `X, y ≥ 0`. -/
theorem pow_add_ge (X y : ℝ) (hX : 0 ≤ X) (hy : 0 ≤ y) (k : ℕ) :
    X ^ (k + 1) + ((k : ℝ) + 1) * X ^ k * y ≤ (X + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (X + y) * (X ^ (k + 1) + ((k : ℝ) + 1) * X ^ k * y) ≤ (X + y) ^ (k + 1 + 1) := by
      rw [pow_succ' (X + y) (k + 1)]
      exact mul_le_mul_of_nonneg_left ih (add_nonneg hX hy)
    have h2 : (X + y) * (X ^ (k + 1) + ((k : ℝ) + 1) * X ^ k * y) =
        X ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * X ^ (k + 1) * y + ((k : ℝ) + 1) * X ^ k * y ^ 2 := by
      push_cast
      ring
    have h3 : 0 ≤ ((k : ℝ) + 1) * X ^ k * y ^ 2 := by positivity
    linarith

/-- Splitting the `(k+1)`-subsets of `insert a s` by whether they contain `a`. -/
theorem sum_powersetCard_insert {α : Type*} [DecidableEq α] (x : α → ℝ) (a : α) (s : Finset α)
    (ha : a ∉ s) (k : ℕ) :
    ∑ T ∈ (insert a s).powersetCard (k + 1), ∏ p ∈ T, x p =
      ∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p + x a * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p := by
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro T hT
    have haT : a ∉ T := fun h => ha ((mem_powersetCard.mp hT).1 h)
    rw [prod_insert haT]
  · intro T hT U hU hTU
    have haT : a ∉ T := fun h => ha ((mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h)
    have haU : a ∉ U := fun h => ha ((mem_powersetCard.mp (Finset.mem_coe.mp hU)).1 h)
    rw [← erase_insert haT, ← erase_insert haU]
    exact congrArg (fun W => erase W a) hTU
  · rw [disjoint_left]
    intro T hT hT'
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT'
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self a U))

/-- `m! * e_m(x) ≤ (∑_{p ∈ s} x p)^m` for `x ≥ 0` on `s`, every `m`. -/
theorem factorial_mul_esymm_le {α : Type*} [DecidableEq α] (x : α → ℝ) (s : Finset α)
    (hx : ∀ p ∈ s, 0 ≤ x p) (m : ℕ) :
    (m.factorial : ℝ) * ∑ T ∈ s.powersetCard m, ∏ p ∈ T, x p ≤ (∑ p ∈ s, x p) ^ m := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert a s ha ih =>
    have hxs : ∀ p ∈ s, 0 ≤ x p := fun p hp => hx p (mem_insert_of_mem hp)
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    have hX : 0 ≤ ∑ p ∈ s, x p := sum_nonneg hxs
    cases m with
    | zero => simp
    | succ k =>
      rw [sum_powersetCard_insert x a s ha k, sum_insert ha]
      have ih1 := ih hxs (k + 1)
      have ih0 := ih hxs k
      have hE0 : 0 ≤ ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p :=
        sum_nonneg fun T hT => prod_nonneg fun p hp => hxs p ((mem_powersetCard.mp hT).1 hp)
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have key := pow_add_ge (∑ p ∈ s, x p) (x a) hX hxa k
      have h2 : ((k : ℝ) + 1) * x a * ((k.factorial : ℝ) * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p) ≤
          ((k : ℝ) + 1) * x a * (∑ p ∈ s, x p) ^ k :=
        mul_le_mul_of_nonneg_left ih0 (by positivity)
      calc ((k + 1).factorial : ℝ) *
            (∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p + x a * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p)
          = ((k + 1).factorial : ℝ) * ∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p +
              ((k : ℝ) + 1) * x a * ((k.factorial : ℝ) * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p) := by
            rw [hfac]; ring
        _ ≤ (∑ p ∈ s, x p) ^ (k + 1) + ((k : ℝ) + 1) * x a * (∑ p ∈ s, x p) ^ k := add_le_add ih1 h2
        _ ≤ (∑ p ∈ s, x p + x a) ^ (k + 1) := by linarith
        _ = (x a + ∑ p ∈ s, x p) ^ (k + 1) := by rw [add_comm]

end PairNorm559
