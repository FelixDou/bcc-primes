import HeadWeights632

namespace HeadCollision632
open Dirty EngineEnd HeadWeights632
open scoped BigOperators
noncomputable section

lemma total_pair_mass (X : Data) (hV : ∀ i, 0 < Vb X i) :
    (∑ ab : Tup X × Tup X, wt X ab.1 * wt X ab.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, total_mass X hV, mul_one]
  exact total_mass X hV

lemma event_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (i j : Fin X.K)
    (p : ℕ) (hp : p ∈ P X i ∩ P X j) :
    (∑ ab : Tup X × Tup X,
      if (ab.1 i).val = p ∧ (ab.2 j).val = p then wt X ab.1 * wt X ab.2 else 0) =
      (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
  classical
  calc
    (∑ ab : Tup X × Tup X,
      if (ab.1 i).val = p ∧ (ab.2 j).val = p then wt X ab.1 * wt X ab.2 else 0) =
        (∑ a : Tup X, if (a i).val = p then wt X a else 0) *
          (∑ b : Tup X, if (b j).val = p then wt X b else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases ha : (a i).val = p <;> by_cases hb : (b j).val = p <;> simp [ha, hb]
    _ = (1 / ((p : ℝ) * Vb X i)) * (1 / ((p : ℝ) * Vb X j)) := by
      rw [marginal X hV i p (Finset.mem_inter.mp hp).1,
        marginal X hV j p (Finset.mem_inter.mp hp).2]
    _ = (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
      simp only [one_div, mul_inv_rev, pow_two]
      ring

lemma bad_mass (X : Data) (hV : ∀ i, 0 < Vb X i) :
    (∑ ab : Tup X × Tup X,
      if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1 * wt X ab.2 else 0) ≤
      ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
        (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
  classical
  let e (i j : Fin X.K) (p : ℕ) (ab : Tup X × Tup X) : ℝ :=
    if (ab.1 i).val = p ∧ (ab.2 j).val = p then wt X ab.1 * wt X ab.2 else 0
  have he (i j : Fin X.K) (p : ℕ) (ab : Tup X × Tup X) : 0 ≤ e i j p ab := by
    dsimp [e]
    split <;> first | exact mul_nonneg (wt_nonneg X _) (wt_nonneg X _) | exact le_rfl
  have hpt (ab : Tup X × Tup X) :
      (if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1 * wt X ab.2 else 0) ≤
        ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j, e i j p ab := by
    by_cases hab : ¬ Nat.Coprime (aval ab.1) (aval ab.2)
    · rw [if_pos hab]
      obtain ⟨i, j, p, hp, ha, hb⟩ := shared_prime X ab.1 ab.2 hab
      have h1 : e i j p ab ≤ ∑ q ∈ P X i ∩ P X j, e i j q ab :=
        Finset.single_le_sum (fun q _ => he i j q ab) hp
      have h2 : (∑ q ∈ P X i ∩ P X j, e i j q ab) ≤
          ∑ l : Fin X.K, ∑ q ∈ P X i ∩ P X l, e i l q ab :=
        Finset.single_le_sum (f := fun l : Fin X.K =>
          ∑ q ∈ P X i ∩ P X l, e i l q ab)
          (fun l _ => Finset.sum_nonneg fun q _ => he i l q ab) (Finset.mem_univ j)
      have h3 : (∑ l : Fin X.K, ∑ q ∈ P X i ∩ P X l, e i l q ab) ≤
          ∑ k : Fin X.K, ∑ l : Fin X.K, ∑ q ∈ P X k ∩ P X l, e k l q ab :=
        Finset.single_le_sum (f := fun k : Fin X.K =>
          ∑ l : Fin X.K, ∑ q ∈ P X k ∩ P X l, e k l q ab)
          (fun k _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun q _ => he k l q ab) (Finset.mem_univ i)
      have hei : e i j p ab = wt X ab.1 * wt X ab.2 := by simp [e, ha, hb]
      rw [hei] at h1
      exact h1.trans (h2.trans h3)
    · rw [if_neg hab]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun p _ => he i j p ab
  calc
    (∑ ab : Tup X × Tup X,
      if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1 * wt X ab.2 else 0) ≤
        ∑ ab : Tup X × Tup X, ∑ i : Fin X.K, ∑ j : Fin X.K,
          ∑ p ∈ P X i ∩ P X j, e i j p ab := Finset.sum_le_sum fun ab _ => hpt ab
    _ = ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
          ∑ ab : Tup X × Tup X, e i j p ab := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
          (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p hp
      exact event_mass X hV i j p hp

end
end HeadCollision632
