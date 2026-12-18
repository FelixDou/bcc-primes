import RegBound

/-!
# Generic operator-norm toolkit for lem:clean (Clean): basic layer

Everything is stated with `Reg.IsBound` and `Reg.normSq` of the frozen RegDefs.lean
(sha256 cb2fcd4e...), and reuses Core's RegBound.lean (sha256 30d2b398..., imports only
RegDefs) for `isBound_add`, `isBound_sum`, `isBound_conjTranspose`, `star_dot_self`, `dot_QQh`.

* `isBound_mono`, `isBound_mul` (composition), `isBound_smul`, `isBound_sub`;
* (G1a) `isBound_submatrix`: a reindexing by injections (rows and columns) is a compression;
 `isBound_reindex` for equivalences;
* (G2) `isBound_diagonal`, `isBound_mult`: `diag u * M * diag v` is bounded by `a * b * c`.
-/

namespace Cln

open Matrix Reg

section
variable {m k l : Type} [Fintype m] [Fintype k] [Fintype l]

theorem normSq_nonneg (v : m → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem isBound_nonneg {M : Matrix m k ℂ} {c : ℝ} (h : IsBound M c) : 0 ≤ c := h.1

theorem isBound_mono {M : Matrix m k ℂ} {c d : ℝ} (h : IsBound M c) (hcd : c ≤ d) :
    IsBound M d := by
  refine ⟨h.1.trans hcd, fun x => (h.2 x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hcd 2) (normSq_nonneg x)

/-- Composition: `‖A B‖ ≤ ‖A‖ ‖B‖`. -/
theorem isBound_mul {A : Matrix m k ℂ} {B : Matrix k l ℂ} {a b : ℝ}
    (hA : IsBound A a) (hB : IsBound B b) : IsBound (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc normSq (A *ᵥ (B *ᵥ x)) ≤ a ^ 2 * normSq (B *ᵥ x) := hA.2 _
    _ ≤ a ^ 2 * (b ^ 2 * normSq x) := mul_le_mul_of_nonneg_left (hB.2 x) (sq_nonneg a)
    _ = (a * b) ^ 2 * normSq x := by ring

theorem normSq_smul (z : ℂ) (v : m → ℂ) : normSq (z • v) = ‖z‖ ^ 2 * normSq v := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem isBound_smul {M : Matrix m k ℂ} {c : ℝ} (h : IsBound M c) (z : ℂ) :
    IsBound (z • M) (‖z‖ * c) := by
  refine ⟨mul_nonneg (norm_nonneg z) h.1, fun x => ?_⟩
  rw [Matrix.smul_mulVec, normSq_smul]
  calc ‖z‖ ^ 2 * normSq (M *ᵥ x) ≤ ‖z‖ ^ 2 * (c ^ 2 * normSq x) :=
        mul_le_mul_of_nonneg_left (h.2 x) (sq_nonneg _)
    _ = (‖z‖ * c) ^ 2 * normSq x := by ring

theorem isBound_neg {M : Matrix m k ℂ} {c : ℝ} (h : IsBound M c) : IsBound (-M) c := by
  have h1 := isBound_smul h (-1)
  rw [norm_neg, norm_one, one_mul, neg_one_smul] at h1
  exact h1

theorem isBound_sub {M N : Matrix m k ℂ} {c d : ℝ} (hM : IsBound M c) (hN : IsBound N d) :
    IsBound (M - N) (c + d) := by
  rw [sub_eq_add_neg]
  exact isBound_add hM (isBound_neg hN)

end

/-! ### (G1a) Compression: a submatrix along injections. -/

section
variable {α β : Type} [Fintype α] [Fintype β]

/-- Restriction along an injection does not increase `normSq`. -/
theorem normSq_comp_le (f : α → β) (hf : Function.Injective f) (x : β → ℂ) :
    normSq (fun i => x (f i)) ≤ normSq x := by
  classical
  unfold normSq
  calc ∑ i, ‖x (f i)‖ ^ 2 = ∑ j ∈ Finset.univ.image f, ‖x j‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hf h)]
    _ ≤ ∑ j, ‖x j‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => sq_nonneg _)

/-- Extension by zero along an injection preserves `normSq`. -/
theorem normSq_extend (g : α → β) (hg : Function.Injective g) (x : α → ℂ) :
    normSq (Function.extend g x (0 : β → ℂ)) = normSq x := by
  unfold normSq
  symm
  apply Fintype.sum_of_injective g hg
  · intro j hj
    rw [Function.extend_apply' x (0 : β → ℂ) j (by simpa using hj)]
    simp
  · intro a
    rw [hg.extend_apply]

end

theorem isBound_submatrix {m k m' k' : Type} [Fintype m] [Fintype k] [Fintype m'] [Fintype k']
    (M : Matrix m k ℂ) {c : ℝ} (hM : IsBound M c) (f : m' → m) (g : k' → k)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsBound (M.submatrix f g) c := by
  refine ⟨hM.1, fun x => ?_⟩
  set y : k → ℂ := Function.extend g x (0 : k → ℂ) with hy
  have hrow : M.submatrix f g *ᵥ x = fun i => (M *ᵥ y) (f i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    apply Fintype.sum_of_injective g hg
    · intro j hj
      rw [hy, Function.extend_apply' x (0 : k → ℂ) j (by simpa using hj)]
      simp
    · intro a
      rw [hy, hg.extend_apply]
  rw [hrow]
  calc normSq (fun i => (M *ᵥ y) (f i)) ≤ normSq (M *ᵥ y) := normSq_comp_le f hf _
    _ ≤ c ^ 2 * normSq y := hM.2 y
    _ = c ^ 2 * normSq x := by rw [hy, normSq_extend g hg]

theorem isBound_reindex {m k m' k' : Type} [Fintype m] [Fintype k] [Fintype m'] [Fintype k']
    (M : Matrix m k ℂ) {c : ℝ} (hM : IsBound M c) (e₁ : m ≃ m') (e₂ : k ≃ k') :
    IsBound (Matrix.reindex e₁ e₂ M) c := by
  rw [Matrix.reindex_apply]
  exact isBound_submatrix M hM _ _ e₁.symm.injective e₂.symm.injective

/-! ### (G2) Multipliers. -/

theorem isBound_diagonal {m : Type} [Fintype m] [DecidableEq m] (u : m → ℂ) {a : ℝ}
    (ha : 0 ≤ a) (hu : ∀ i, ‖u i‖ ≤ a) : IsBound (diagonal u) a := by
  refine ⟨ha, fun x => ?_⟩
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2) (sq_nonneg _)

/-- (G2) `IsBound (diag u * M * diag v) (a * b * c)` when `|u| ≤ a`, `|v| ≤ b`, `IsBound M c`. -/
theorem isBound_mult {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (M : Matrix m k ℂ) {c : ℝ} (hM : IsBound M c) (u : m → ℂ) (v : k → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∀ i, ‖u i‖ ≤ a) (hv : ∀ j, ‖v j‖ ≤ b) :
    IsBound (diagonal u * M * diagonal v) (a * b * c) := by
  have h := isBound_mul (isBound_mul (isBound_diagonal u ha hu) hM) (isBound_diagonal v hb hv)
  have he : a * c * b = a * b * c := by ring
  rw [he] at h
  exact h

end Cln
