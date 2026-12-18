import Mathlib

namespace FundLemmaWeightTail

open Finset

theorem factorial_lower (n : ℕ) (hn : 2 ≤ n) :
    Real.exp 2 / 2 * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    rw [this]; simp [Nat.factorial]; field_simp; ring_nf; norm_num
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    -- (1 + 1/m)^m ≤ e
    have key : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 / (m : ℝ))
      have h0 : 0 ≤ 1 + 1 / (m : ℝ) := by positivity
      calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m :=
            pow_le_pow_left₀ h0 (by linarith) m
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp
    -- ((m+1)/e)^(m+1) = (m/e)^m * (1+1/m)^m * (m+1)/e
    have hid : (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
        = ((m : ℝ) / Real.exp 1) ^ m * (1 + 1 / (m : ℝ)) ^ m * (((m : ℝ) + 1) / Real.exp 1) := by
      push_cast
      have : (1 + 1 / (m : ℝ)) = ((m : ℝ) + 1) / m := by field_simp
      rw [this, div_pow, div_pow, div_pow, pow_succ, pow_succ]
      field_simp
    rw [hid, Nat.factorial_succ]; push_cast
    have hA : 0 ≤ Real.exp 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m := by positivity
    have hB : 0 ≤ ((m : ℝ) + 1) / Real.exp 1 := by positivity
    calc Real.exp 2 / 2 * (((m : ℝ) / Real.exp 1) ^ m * (1 + 1 / (m : ℝ)) ^ m * (((m : ℝ) + 1) / Real.exp 1))
        = (Real.exp 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m) * (1 + 1 / (m : ℝ)) ^ m * (((m : ℝ) + 1) / Real.exp 1) := by ring
      _ ≤ (Real.exp 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m) * Real.exp 1 * (((m : ℝ) + 1) / Real.exp 1) := by
          gcongr
      _ = (Real.exp 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m) * ((m : ℝ) + 1) := by field_simp
      _ ≤ (m.factorial : ℝ) * ((m : ℝ) + 1) := by gcongr
      _ = ((m : ℝ) + 1) * (m.factorial : ℝ) := by ring


noncomputable def a : ℝ := Real.exp (10 / 9) / 9

theorem a_pos : 0 < a := by unfold a; positivity

theorem e_lt : Real.exp 1 < (11 : ℝ) / 4 := by
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith

theorem a_lt : a < (11 : ℝ) / 32 := by
  have h9 : Real.exp (1 / 9) < 1 / (1 - 1 / 9) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have hsplit : Real.exp (10 / 9) = Real.exp 1 * Real.exp (1 / 9) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hmul : Real.exp 1 * Real.exp (1 / 9) < (11 / 4 : ℝ) * (9 / 8) := by
    calc
      _ < (11 / 4 : ℝ) * Real.exp (1 / 9) :=
        mul_lt_mul_of_pos_right e_lt (Real.exp_pos _)
      _ < (11 / 4 : ℝ) * (9 / 8) := by
        apply mul_lt_mul_of_pos_left _ (by norm_num)
        norm_num at h9 ⊢
        exact h9
  unfold a
  rw [hsplit]
  linarith

theorem ae_le_one : a * Real.exp 1 ≤ 1 := by
  have h := mul_le_mul (le_of_lt a_lt) (le_of_lt e_lt)
    (le_of_lt (Real.exp_pos 1)) (by norm_num : (0 : ℝ) ≤ 11 / 32)
  norm_num at h
  linarith

theorem coefficient_le : 2 * Real.exp 1 * a ^ 2 ≤ 1 - a := by
  have ha : 0 ≤ a := le_of_lt a_pos
  have he : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  have hasq : a ^ 2 ≤ (11 / 32 : ℝ) ^ 2 := by nlinarith [a_lt]
  have hprod := mul_le_mul (by linarith [e_lt] : 2 * Real.exp 1 ≤ 2 * (11 / 4 : ℝ))
    hasq (sq_nonneg a) (by norm_num : (0 : ℝ) ≤ 2 * (11 / 4))
  nlinarith [a_lt]

theorem term_le_geometric (n : ℕ) (hn : 2 ≤ n) :
    (((n : ℝ) * a / Real.exp 1) ^ n / (n.factorial : ℝ)) ≤
      (2 / Real.exp 1 ^ 2) * a ^ n := by
  have hf : (0 : ℝ) < n.factorial := by positivity
  have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hfac := factorial_lower n hn
  have ha : 0 ≤ a := le_of_lt a_pos
  have hC : 0 ≤ (2 / Real.exp 1 ^ 2) * a ^ n := by positivity
  rw [div_le_iff₀ hf]
  calc
    ((n : ℝ) * a / Real.exp 1) ^ n =
      ((2 / Real.exp 1 ^ 2) * a ^ n) *
        (Real.exp 2 / 2 * ((n : ℝ) / Real.exp 1) ^ n) := by
      rw [he2, div_pow, mul_pow, div_pow]
      field_simp
    _ ≤ ((2 / Real.exp 1 ^ 2) * a ^ n) * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfac hC

theorem all_integer_tail (S : Finset ℕ) (t : ℝ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ t < (n : ℝ)) :
    (∑ n ∈ S, (((n : ℝ) * a / Real.exp 1) ^ n / (n.factorial : ℝ))) ≤
      Real.exp (-1 - t) := by
  by_cases hne : S.Nonempty
  · let m : ℕ := S.min' hne
    let M : ℕ := S.max' hne + 1
    have hmS : m ∈ S := Finset.min'_mem S hne
    have hm2 : 2 ≤ m := (hS m hmS).1
    have hmt : t < (m : ℝ) := (hS m hmS).2
    have ha : 0 ≤ a := le_of_lt a_pos
    have ha1 : a < 1 := by linarith [a_lt]
    have hd : 0 < 1 - a := by linarith
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hC : 0 ≤ 2 / Real.exp 1 ^ 2 := by positivity
    have hsub : S ⊆ Ico m M := by
      intro n hn
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le S n hn,
        Nat.lt_succ_of_le (Finset.le_max' S n hn)⟩
    have hgeom : (∑ n ∈ S, a ^ n) ≤ a ^ m / (1 - a) := by
      calc
        _ ≤ ∑ n ∈ Ico m M, a ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
        _ ≤ a ^ m / (1 - a) := geom_sum_Ico_le_of_lt_one ha ha1
    have hq : (∑ n ∈ S, (((n : ℝ) * a / Real.exp 1) ^ n / (n.factorial : ℝ))) ≤
        (2 / Real.exp 1 ^ 2) * (a ^ m / (1 - a)) := by
      calc
        _ ≤ ∑ n ∈ S, (2 / Real.exp 1 ^ 2) * a ^ n := by
          apply Finset.sum_le_sum
          intro n hn
          exact term_le_geometric n (hS n hn).1
        _ = (2 / Real.exp 1 ^ 2) * ∑ n ∈ S, a ^ n := by rw [Finset.mul_sum]
        _ ≤ (2 / Real.exp 1 ^ 2) * (a ^ m / (1 - a)) :=
          mul_le_mul_of_nonneg_left hgeom hC
    have hexpm : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
      simpa using Real.exp_nat_mul (1 : ℝ) m
    have hpow : (a * Real.exp 1) ^ m ≤ (a * Real.exp 1) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) ae_le_one hm2
    have hprod : a ^ m * Real.exp (1 + t) ≤ Real.exp 1 * (a * Real.exp 1) ^ 2 := by
      calc
        _ = Real.exp 1 * (a ^ m * Real.exp t) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp 1 * (a ^ m * Real.exp (m : ℝ)) := by
          gcongr
        _ = Real.exp 1 * (a * Real.exp 1) ^ m := by rw [hexpm, mul_pow]
        _ ≤ Real.exp 1 * (a * Real.exp 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow he.le
    have hcancel : Real.exp (-1 - t) * Real.exp (1 + t) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2 <;> ring
    apply (mul_le_mul_iff_of_pos_right (Real.exp_pos (1 + t))).mp
    rw [hcancel]
    calc
      _ ≤ ((2 / Real.exp 1 ^ 2) * (a ^ m / (1 - a))) * Real.exp (1 + t) :=
        mul_le_mul_of_nonneg_right hq (le_of_lt (Real.exp_pos _))
      _ = ((2 / Real.exp 1 ^ 2) / (1 - a)) * (a ^ m * Real.exp (1 + t)) := by ring
      _ ≤ ((2 / Real.exp 1 ^ 2) / (1 - a)) * (Real.exp 1 * (a * Real.exp 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 2 * Real.exp 1 * a ^ 2 / (1 - a) := by field_simp
      _ ≤ 1 := (div_le_one hd).mpr coefficient_le
  · have hSE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hSE, Finset.sum_empty]
    exact le_of_lt (Real.exp_pos _)

end FundLemmaWeightTail
