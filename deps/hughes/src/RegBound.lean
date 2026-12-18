import RegDefs

/-!
# Elementary facts about `normSq` and `IsBound` (helper for Submult): sums of bounds bound sums,
a bound of `M` bounds `Mᴴ`, Cauchy–Schwarz, and `⟨u, Q Qᴴ u⟩ = ‖Qᴴ u‖²`.
-/

namespace Reg

open Matrix

section

variable {m k : Type} [Fintype m] [Fintype k]

theorem normSq_nonneg' (v : m → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem normSq_eq (v : m → ℂ) : normSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  rfl

theorem isBound_iff (M : Matrix m k ℂ) (c : ℝ) (hc : 0 ≤ c) :
    IsBound M c ↔ ∀ x : k → ℂ, ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
      c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ := by
  unfold IsBound
  simp only [hc, true_and, normSq_eq]
  refine forall_congr' (fun x => ?_)
  rw [← mul_pow]
  exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))

theorem isBound_add {M N : Matrix m k ℂ} {a b : ℝ} (hM : IsBound M a) (hN : IsBound N b) :
    IsBound (M + N) (a + b) := by
  have ha := hM.1
  have hb := hN.1
  rw [isBound_iff _ _ ha] at hM
  rw [isBound_iff _ _ hb] at hN
  rw [isBound_iff _ _ (add_nonneg ha hb)]
  intro x
  rw [Matrix.add_mulVec, WithLp.toLp_add]
  calc _ ≤ ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ +
        ‖(WithLp.toLp 2 (N *ᵥ x) : EuclideanSpace ℂ m)‖ := norm_add_le _ _
    _ ≤ a * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ + b * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ :=
        add_le_add (hM x) (hN x)
    _ = (a + b) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ := by ring

theorem isBound_zero : IsBound (0 : Matrix m k ℂ) 0 := by
  refine ⟨le_refl 0, fun x => ?_⟩
  simp [normSq, Matrix.zero_mulVec]

theorem isBound_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (M : ι → Matrix m k ℂ) (c : ι → ℝ)
    (h : ∀ i ∈ s, IsBound (M i) (c i)) : IsBound (∑ i ∈ s, M i) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isBound_zero (m := m) (k := k))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isBound_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem star_dot_self (v : m → ℂ) : star v ⬝ᵥ v = ((normSq v : ℝ) : ℂ) := by
  simp only [dotProduct, normSq, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.conj_mul']
  rfl

theorem norm_dot_le (x w : m → ℂ) : ‖star x ⬝ᵥ w‖ ≤
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ m)‖ := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ m) (WithLp.toLp 2 w)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    dotProduct_comm] at this

theorem isBound_conjTranspose {M : Matrix m k ℂ} {c : ℝ} (h : IsBound M c) : IsBound Mᴴ c := by
  have hc := h.1
  rw [isBound_iff _ _ hc] at h ⊢
  intro x
  have key : ((normSq (Mᴴ *ᵥ x) : ℝ) : ℂ) = star x ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ x)) := by
    rw [← star_dot_self, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec]
  have h1 : ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ *
        (c * ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖) := by
    rw [← normSq_eq]
    have h2 := norm_dot_le x (M *ᵥ (Mᴴ *ᵥ x))
    rw [← key, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg' _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  by_cases hy : ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ = 0
  · rw [hy]
    exact mul_nonneg hc (norm_nonneg _)
  · have hpos : 0 < ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    have h3 : ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ *
        ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ ≤
        (c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖) *
          ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ := by
      nlinarith [h1]
    exact le_of_mul_le_mul_right h3 hpos

theorem dot_QQh (Q : Matrix m k ℂ) (u : m → ℂ) :
    star u ⬝ᵥ ((Q * Qᴴ) *ᵥ u) = ((normSq (Qᴴ *ᵥ u) : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← star_dot_self, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

end

end Reg
