import TypeIPieces972
noncomputable section
namespace F993ProductCert
theorem step_certificate (m : Real) (hm : 0 < m) :
  (3*m/(m+1) - (3*(m-1)/m)*(1+1/((m+1)*m)))*m^2*(m+1) = 3 := by
  have hm0 : Not (m = 0) := ne_of_gt hm
  have hm1 : Not (m+1 = 0) := by linarith
  field_simp
  <;> ring

end F993ProductCert

noncomputable section
open Finset Real
namespace F993ProductTools

theorem step_bound (m : ℝ) (hm : 0 < m) :
    (3*(m-1)/m)*(1+1/((m+1)*m)) ≤ 3*m/(m+1) := by
  have hd : 0 < m^2*(m+1) := by positivity
  have heq : 3*m/(m+1) - (3*(m-1)/m)*(1+1/((m+1)*m)) =
      3/(m^2*(m+1)) := by
    apply (eq_div_iff hd.ne').mpr
    simpa only [mul_assoc] using F993ProductCert.step_certificate m hm
  apply sub_nonneg.mp
  rw [heq]
  positivity

theorem prod_bound (M : ℕ) (hM : 2 ≤ M) :
    (∏ n ∈ Icc 2 M, (1 + 1/((n : ℝ)*(n-1)))) ≤ 3*((M : ℝ)-1)/M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ M+1)]
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hf : 0 ≤ 1+1/(((M+1 : ℕ) : ℝ)*(((M+1 : ℕ) : ℝ)-1)) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        (show 0 ≤ 1+1/(((M : ℝ)+1)*M) by positivity)
    calc
      _ ≤ (3*((M : ℝ)-1)/M) *
          (1+1/(((M+1 : ℕ) : ℝ)*(((M+1 : ℕ) : ℝ)-1))) :=
        mul_le_mul_of_nonneg_right ih hf
      _ = (3*((M : ℝ)-1)/M)*(1+1/(((M : ℝ)+1)*M)) := by push_cast; ring
      _ ≤ 3*(M : ℝ)/((M : ℝ)+1) := step_bound M hM0
      _ = 3*(((M+1 : ℕ) : ℝ)-1)/((M+1 : ℕ) : ℝ) := by push_cast; ring

theorem prod_le_three (M : ℕ) :
    (∏ n ∈ Icc 2 M, (1 + 1/((n : ℝ)*(n-1)))) ≤ 3 := by
  by_cases hM : 2 ≤ M
  · have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    calc
      _ ≤ 3*((M : ℝ)-1)/M := prod_bound M hM
      _ ≤ 3 := (div_le_iff₀ hM0).mpr (by linarith)
  · have hs : Icc 2 M = ∅ := by simp only [Icc_eq_empty_iff]; omega
    rw [hs, prod_empty]
    norm_num

theorem prod_subset_le_three (M : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 2 M) :
    (∏ n ∈ S, (1 + 1/((n : ℝ)*(n-1)))) ≤ 3 := by
  have hf : ∀ n ∈ Icc 2 M, 0 ≤ 1/((n : ℝ)*(n-1)) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) ≤ n := by linarith
    exact one_div_nonneg.mpr (mul_nonneg hn0 (by linarith))
  calc
    _ ≤ ∏ n ∈ Icc 2 M, (1 + 1/((n : ℝ)*(n-1))) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hS
        (fun n hn => by linarith [hf n (hS hn)])
        (fun n hn _ => by linarith [hf n hn])
    _ ≤ 3 := prod_le_three M

theorem prime_prod_le_three (M : ℕ) :
    (∏ p ∈ Nat.primesLE M, (1 + 1/((p : ℝ)*(p-1)))) ≤ 3 := by
  apply prod_subset_le_three M
  intro p hp
  obtain ⟨hpM, hpp⟩ := Nat.mem_primesLE.mp hp
  exact mem_Icc.mpr ⟨hpp.two_le, hpM⟩

end F993ProductTools
