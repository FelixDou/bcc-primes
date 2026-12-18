import Chi4Alt1386

namespace Chi4Log1386
open Finset Chi4Alt1386

noncomputable def f (i : ℕ) : ℝ := Real.log (2*(i:ℝ)+3)/(2*(i:ℝ)+3)

lemma f_nonneg (i : ℕ) : 0 ≤ f i := by
  apply div_nonneg
  · apply Real.log_nonneg
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · positivity

lemma f_antitone : Antitone f := by
  have he : Real.exp 1 ≤ (3:ℝ) := by linarith [Real.exp_one_lt_d9]
  intro i j hij
  apply Real.log_div_self_antitoneOn
  · change Real.exp 1 ≤ 2*(i:ℝ)+3
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · change Real.exp 1 ≤ 2*(j:ℝ)+3
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hij) 3

lemma reindex (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * Real.log n / (n:ℝ)) =
    ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i *
      (Real.log (2*(i:ℝ)+1)/(2*(i:ℝ)+1)) := by
  simpa [c, Nat.cast_add, Nat.cast_mul, mul_div_assoc] using
    sum_all (fun n => Real.log n / (n:ℝ)) N

lemma tail (k : ℕ) :
    (∑ i ∈ range (k+1), (-1:ℝ)^i * (Real.log (2*(i:ℝ)+1)/(2*(i:ℝ)+1))) =
      -(∑ i ∈ range k, (-1:ℝ)^i * f i) := by
  rw [sum_range_succ']
  norm_num only [Nat.cast_zero, mul_zero, zero_add, Real.log_one, zero_div, mul_zero,
    add_zero]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.cast_add, Nat.cast_one, pow_succ, f]
  rw [show 2*((i:ℝ)+1)+1 = 2*(i:ℝ)+3 by ring]
  ring

theorem main : SqTwistPlan.Chi4Log := by
  intro N
  rw [reindex]
  generalize (N+1)/2 = k
  cases k with
  | zero => simp
  | succ k =>
    rw [tail, abs_neg]
    have hb := alt_bounds f f_antitone f_nonneg k
    rw [abs_of_nonneg hb.1]
    refine hb.2.trans ?_
    unfold f
    norm_num only [Nat.cast_zero, mul_zero, zero_add]
    exact (div_le_one (by norm_num)).mpr (Real.log_le_self (by norm_num))

end Chi4Log1386
