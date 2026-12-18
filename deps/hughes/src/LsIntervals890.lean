import TypeIPlan

namespace Price890

open Classical Finset

noncomputable def primitiveIndices (Q : ℕ) : Finset (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) :=
  (range Q).sigma (fun j => (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
    (fun χ => χ.IsPrimitive))

lemma intIoc_sum {E : Type*} [AddCommMonoid E] (M N : ℕ) (f : ℤ → E) :
    ∑ z ∈ Ioc (M : ℤ) ((M : ℤ) + N), f z =
      ∑ n ∈ Ioc M (M + N), f (n : ℤ) := by
  symm
  apply sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    simp only [mem_Ioc] at hn ⊢
    exact_mod_cast hn
  · intro n hn m hm h
    exact_mod_cast h
  · intro z hz
    simp only [mem_Ioc] at hz
    refine ⟨z.toNat, ?_, ?_⟩
    · simp only [mem_Ioc]
      omega
    · omega
  · intro n hn
    rfl

lemma mlsNat (hLS : TypeIPlan.LargeSieve) {Q : ℕ} (hQ : 1 ≤ Q) (M N : ℕ) (c : ℕ → ℂ) :
    ∑ i ∈ primitiveIndices Q, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient *
      ‖∑ n ∈ Ioc M (M + N), c n * i.2 (n : ZMod (i.1 + 1))‖ ^ 2 ≤
      (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖c n‖ ^ 2 := by
  have h := hLS hQ (fun z : ℤ => c z.toNat) (M : ℤ) N
  simp_rw [intIoc_sum] at h
  unfold primitiveIndices
  rw [sum_sigma]
  simp_rw [← mul_sum]
  simpa using h

lemma masked_sum (M N : ℕ) (A : Finset ℕ) (hA : A ⊆ Ioc M (M + N))
    (c : ℕ → ℂ) (q : ℕ) (ψ : DirichletCharacter ℂ q) :
    ∑ n ∈ Ioc M (M + N), (if n ∈ A then c n else 0) * ψ (n : ZMod q) =
      ∑ n ∈ A, c n * ψ (n : ZMod q) := by
  classical
  calc
    _ = ∑ n ∈ A, (if n ∈ A then c n else 0) * ψ (n : ZMod q) := by
      symm
      apply sum_subset hA
      intro n hn hnA
      simp [hnA]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      simp [hn]

lemma mlsSubset (hLS : TypeIPlan.LargeSieve) {Q : ℕ} (hQ : 1 ≤ Q) (M N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Ioc M (M + N)) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    ∑ i ∈ primitiveIndices Q, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient *
      ‖∑ n ∈ A, c n * i.2 (n : ZMod (i.1 + 1))‖ ^ 2 ≤
      (N + 2 * (Q : ℝ) ^ 2) * N := by
  classical
  have h := mlsNat hLS hQ M N (fun n => if n ∈ A then c n else 0)
  simp_rw [masked_sum M N A hA c] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ _n ∈ Ioc M (M + N), (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · nlinarith [hc n, norm_nonneg (c n)]
      · simp
    _ = (N : ℝ) := by simp

end Price890
