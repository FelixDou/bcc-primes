import DirtyT4

namespace Dirty.Norm279
open Reg Matrix

lemma kPsi_sub (X : Data) (k : Kern) (s t : State (setup X)) :
    kPsi X k s t = kRaw X k s t - kComp X k s t := by
  simp only [kPsi, kRaw, kComp, Psi, PsiRaw, PsiComp, mul_sub]

lemma AAAof_sub (D : Setup) (good : State D → Prop)
    (a b : State D → State D → ℂ) :
    AAAof D good (fun s t => a s t - b s t) = AAAof D good a - AAAof D good b := by
  classical
  ext s t
  simp only [AAAof, Matrix.sub_apply]
  split_ifs <;> simp [mul_sub]

lemma MSI_sub (D : Setup) (a b : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) :
    MSI D (a - b) St I = MSI D a St I - MSI D b St I := by
  ext s t
  simp only [MSI, Matrix.sub_apply, sub_mul]

lemma MB_sub (D : Setup) (a b : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (B : ℕ) :
    MB D (a - b) St I B = MB D a St I B - MB D b St I B := by
  ext s t
  simp only [MB, MSI, Matrix.submatrix_apply, Matrix.sub_apply, sub_mul]

lemma MB_kPsi (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin (setup X).K)) (B : ℕ) :
    MB (setup X) (AAAof (setup X) good (kPsi X k)) St I B =
      MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B -
      MB (setup X) (AAAof (setup X) good (kComp X k)) St I B := by
  have h : kPsi X k = fun s t => kRaw X k s t - kComp X k s t :=
    funext fun s => funext fun t => kPsi_sub X k s t
  rw [h, AAAof_sub, MB_sub]

lemma normSq_euclidean {ι : Type} [Fintype ι] (x : ι → ℂ) :
    normSq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma bound_norm {m n : Type} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} {c : ℝ} (h : IsBound M c) (x : n → ℂ) :
    ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
      c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.1 (norm_nonneg _))).mp
  simpa only [normSq_euclidean, mul_pow] using h.2 x

lemma isBound_sub {m n : Type} [Fintype m] [Fintype n]
    {M N : Matrix m n ℂ} {c d : ℝ} (hM : IsBound M c) (hN : IsBound N d) :
    IsBound (M - N) (c + d) := by
  refine ⟨add_nonneg hM.1 hN.1, fun x => ?_⟩
  have h : ‖(WithLp.toLp 2 ((M - N) *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
      (c + d) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ := by
    calc
      _ = ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m) -
          WithLp.toLp 2 (N *ᵥ x)‖ := by rw [Matrix.sub_mulVec, WithLp.toLp_sub]
      _ ≤ ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ +
          ‖(WithLp.toLp 2 (N *ᵥ x) : EuclideanSpace ℂ m)‖ := norm_sub_le _ _
      _ ≤ c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ +
          d * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ :=
        add_le_add (bound_norm hM x) (bound_norm hN x)
      _ = _ := (add_mul _ _ _).symm
  simpa only [normSq_euclidean, mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hM.1 hN.1) (norm_nonneg _))).mpr h

lemma isBound_mono {m n : Type} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} {c d : ℝ} (h : IsBound M c) (hcd : c ≤ d) : IsBound M d := by
  refine ⟨h.1.trans hcd, fun x => (h.2 x).trans ?_⟩
  apply mul_le_mul_of_nonneg_right ((sq_le_sq₀ h.1 (h.1.trans hcd)).mpr hcd)
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Dirty.Norm279
