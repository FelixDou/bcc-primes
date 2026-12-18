import TypeIAssemblyDefs972
noncomputable section
open Classical Finset
namespace F993Reciprocal

theorem bound (Q : ℕ) :
    (∑ n ∈ Icc 1 Q, (n.divisors.card : ℝ)/(n : ℝ)) ≤ (1+Real.log Q)^2 := by
  let f : ArithmeticFunction ℝ := ⟨fun n => 1/(n : ℝ), by simp⟩
  have hf : ∀ n : ℕ, f n = 1/(n : ℝ) := fun _ => rfl
  have hconv : ∀ n : ℕ, (f*f) n = (n.divisors.card : ℝ)/(n : ℝ) := by
    intro n
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a*f b)]
    calc
      _ = ∑ d ∈ n.divisors, (1/(n : ℝ)) := by
        apply sum_congr rfl
        intro d hd
        rw [hf,hf,one_div_mul_one_div,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
      _ = _ := by simp [div_eq_mul_inv]
  have hset : ∀ m : ℕ, Icc 1 m = Ioc 0 m := by intro m; ext n; simp; omega
  have hharm : (∑ d ∈ Ioc 0 Q, f d) ≤ 1+Real.log Q := by
    simp only [hf]
    rw [← hset]
    have h := harmonic_le_one_add_log Q
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
    simpa using h
  rw [hset]
  calc
    _ = ∑ n ∈ Ioc 0 Q, (f*f) n := by simp only [hconv]
    _ = ∑ d ∈ Ioc 0 Q, f d*∑ e ∈ Ioc 0 (Q/d), f e :=
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f f Q
    _ ≤ ∑ d ∈ Ioc 0 Q, f d*∑ e ∈ Ioc 0 Q, f e := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (by rw [hf]; positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨he1,he2⟩ := mem_Ioc.mp he
        exact mem_Ioc.mpr ⟨he1,he2.trans (Nat.div_le_self Q d)⟩
      · intro e _ _; rw [hf]; positivity
    _ = (∑ d ∈ Ioc 0 Q, f d)^2 := by rw [← sum_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg (fun d _ => by rw [hf]; positivity)) hharm 2

end F993Reciprocal
