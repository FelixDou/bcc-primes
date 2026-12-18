import ZsPlan

open scoped ComplexConjugate
open Finset

namespace DualProof689

lemma norm_sq_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma power_pair (k : ℕ) (hk : 1 ≤ k) (u v : ℝ) :
    (k : ℂ) ^ (((u - v : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) ^ ((u : ℂ) * Complex.I) *
        conj ((k : ℂ) ^ ((v : ℂ) * Complex.I)) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have harg : (k : ℂ).arg ≠ Real.pi := by
    have h : (k : ℂ).arg = 0 := by
      simp
    rw [h]
    exact ne_of_lt Real.pi_pos
  have hc : (k : ℂ) ^ (-((v : ℂ) * Complex.I)) =
      conj ((k : ℂ) ^ ((v : ℂ) * Complex.I)) := by
    simpa using Complex.cpow_conj (k : ℂ) ((v : ℂ) * Complex.I) harg
  rw [← hc, ← Complex.cpow_add _ _ hk0]
  congr 1
  push_cast
  ring

lemma gram_expand {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (c : α → ℂ) :
    ∑ k ∈ K, ‖∑ i ∈ I, c i * a i k‖ ^ 2 =
      (∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k))).re := by
  have h : (∑ k ∈ K, (∑ i ∈ I, c i * a i k) *
      conj (∑ j ∈ I, c j * a j k)) =
      ∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k)) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have h' := congrArg Complex.re h
  simpa only [Complex.re_sum, ← norm_sq_re] using h'

lemma gram_norm_symm {α β : Type*} (K : Finset β) (a : α → β → ℂ) (i j : α) :
    ‖∑ k ∈ K, a i k * conj (a j k)‖ =
      ‖∑ k ∈ K, a j k * conj (a i k)‖ := by
  have h : (∑ k ∈ K, a i k * conj (a j k)) =
      conj (∑ k ∈ K, a j k * conj (a i k)) := by
    simp only [map_sum, map_mul, Complex.conj_conj]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h, Complex.norm_conj]

lemma schur {α : Type*} (I : Finset α) (g : α → α → ℝ) (x : α → ℝ) (M : ℝ)
    (hg : ∀ i j, 0 ≤ g i j) (hsym : ∀ i j, g i j = g j i)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, g i j ≤ M) :
    ∑ i ∈ I, ∑ j ∈ I, x i * x j * g i j ≤ M * ∑ i ∈ I, (x i) ^ 2 := by
  have hpoint : (∑ i ∈ I, ∑ j ∈ I, x i * x j * g i j) ≤
      ∑ i ∈ I, ∑ j ∈ I, ((x i)^2 * g i j + (x j)^2 * g i j) / 2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_nonneg (sq_nonneg (x i - x j)) (hg i j)
    nlinarith
  have hswap : (∑ i ∈ I, ∑ j ∈ I, (x j)^2 * g i j) =
      ∑ i ∈ I, ∑ j ∈ I, (x i)^2 * g i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j i]
  have hcollapse : (∑ i ∈ I, ∑ j ∈ I,
      ((x i)^2 * g i j + (x j)^2 * g i j) / 2) =
      ∑ i ∈ I, (x i)^2 * (∑ j ∈ I, g i j) := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hswap]
    simp_rw [← Finset.mul_sum]
    ring
  calc
    _ ≤ ∑ i ∈ I, (x i)^2 * (∑ j ∈ I, g i j) := hpoint.trans_eq hcollapse
    _ ≤ ∑ i ∈ I, (x i)^2 * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma adjoint_bound {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (c : α → ℂ) (M : ℝ)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, a i k * conj (a j k)‖ ≤ M) :
    ∑ k ∈ K, ‖∑ i ∈ I, c i * a i k‖ ^ 2 ≤ M * ∑ i ∈ I, ‖c i‖ ^ 2 := by
  calc
    _ = (∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k))).re := gram_expand I K a c
    _ ≤ ∑ i ∈ I, ∑ j ∈ I,
        ‖c i‖ * ‖c j‖ * ‖∑ k ∈ K, a i k * conj (a j k)‖ := by
      simp only [Complex.re_sum]
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa only [norm_mul, Complex.norm_conj] using
        Complex.re_le_norm (c i * conj (c j) * (∑ k ∈ K, a i k * conj (a j k)))
    _ ≤ _ := schur I (fun i j => ‖∑ k ∈ K, a i k * conj (a j k)‖)
      (fun i => ‖c i‖) M (fun _ _ => norm_nonneg _) (gram_norm_symm K a) hrow

lemma finite_dual {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (b : β → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, a i k * conj (a j k)‖ ≤ M) :
    ∑ i ∈ I, ‖∑ k ∈ K, b k * a i k‖ ^ 2 ≤ M * ∑ k ∈ K, ‖b k‖ ^ 2 := by
  let A : α → ℂ := fun i => ∑ k ∈ K, b k * a i k
  let c : β → ℂ := fun k => ∑ i ∈ I, conj (A i) * a i k
  let S : ℝ := ∑ i ∈ I, ‖A i‖ ^ 2
  let B : ℝ := ∑ k ∈ K, ‖b k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hid : (∑ k ∈ K, b k * c k) = ∑ i ∈ I, A i * conj (A i) := by
    dsimp [c]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [A]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hreal : S = (∑ k ∈ K, b k * c k).re := by
    rw [hid, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => norm_sq_re (A i))
  have hle : S ≤ ∑ k ∈ K, ‖b k‖ * ‖c k‖ := by
    rw [hreal]
    calc
      _ ≤ ‖∑ k ∈ K, b k * c k‖ := Complex.re_le_norm _
      _ ≤ ∑ k ∈ K, ‖b k * c k‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul]
  have hT : 0 ≤ ∑ k ∈ K, ‖b k‖ * ‖c k‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsq : S^2 ≤ B * (∑ k ∈ K, ‖c k‖^2) := by
    calc
      _ ≤ (∑ k ∈ K, ‖b k‖ * ‖c k‖)^2 := by nlinarith
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq K (fun k => ‖b k‖) (fun k => ‖c k‖)
  have hc : (∑ k ∈ K, ‖c k‖^2) ≤ M * S := by
    simpa only [c, S, Complex.norm_conj] using
      adjoint_bound I K a (fun i => conj (A i)) M hrow
  have hsq2 : S^2 ≤ B * (M * S) :=
    hsq.trans (mul_le_mul_of_nonneg_left hc hB)
  change S ≤ M * B
  by_cases hzero : S = 0
  · rw [hzero]
    exact mul_nonneg hM hB
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    nlinarith

/-- The frozen Dual statement at the paper line 1119, without any input node. -/
theorem dual : ArcsZSPlan.Dual := by
  intro I t K b M hK hM hrow
  apply finite_dual I K (fun i k => (k : ℂ) ^ ((t i : ℂ) * Complex.I)) b M hM
  intro i hi
  convert hrow i hi using 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact (power_pair k (hK k hk) (t i) (t j)).symm

end DualProof689
