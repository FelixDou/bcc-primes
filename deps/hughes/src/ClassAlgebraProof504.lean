import ClassCRT504
namespace ClassAlgebraProof504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 ClassBase504 ClassCRT504 Matrix

lemma modulus_squarefree (Sp : Finset ℕ) (h : ∀ p ∈ Sp,p.Prime) : Squarefree (modulus Sp) := by
  induction Sp using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    rw [modulus,Finset.prod_insert hp]
    apply (Nat.squarefree_mul ?_).mpr
    · exact ⟨(h p (Finset.mem_insert_self _ _)).squarefree,
        ih (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (h p (Finset.mem_insert_self _ _)).coprime_iff_not_dvd.mpr
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq (h p (Finset.mem_insert_self _ _))
        (h q (Finset.mem_insert_of_mem hq))).mp hd
      exact hp (he ▸ hq)


 theorem algebra : RootDecomp479.ClassAlgebra := by
  intro ν Sp lam hp
  have hprime : ∀ p ∈ Sp,p.Prime := fun p h => (hp p h).1
  refine ⟨modulus_squarefree Sp hprime,classes_finite Sp ν lam hprime,
    classes_card Sp ν lam hp,?_⟩
  rw [classes_card Sp ν lam hp,group_card Sp hprime]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hmem
  have hp2 := (hprime p hmem).two_le
  have hp1 : (1 : ℕ) ≤ p := by omega
  have hp21 : 1 ≤ p^2 := Nat.one_le_pow _ _ (by omega : 0 < p)
  rw [Nat.cast_sub hp1,Nat.cast_sub hp21,Nat.cast_pow]
  norm_num only [Nat.cast_one]
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp2
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm : (p : ℝ)-1 ≠ 0 := by linarith
  have hpp : (p : ℝ)+1 ≠ 0 := by linarith
  have hf : (p : ℝ)^2-1=((p : ℝ)-1)*((p : ℝ)+1) := by ring
  rw [hf]
  field_simp
  <;> ring
end ClassAlgebraProof504
