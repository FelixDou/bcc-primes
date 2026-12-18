import RegDefs

/-!
# Abstract `ℓ²` bounds for P5 (`Clean.BlockRed`, node n28)

* `normSq_add3`, `isBound_add3` : three pieces with bound `β` give bound `3 β`
 (`|a+b+c|² ≤ 3(|a|²+|b|²+|c|²)`, no operator-norm triangle inequality needed);
* `block_bound` : a matrix whose nonzero entries join row class `f s` to column class `g t = f s`, and
 which is bounded on every class, is bounded;
* `compress_bound` : the compression `T r c = σ u(r) v(c) E(φr r, φc c)` of a bounded `E` along injective
 maps, with `‖u‖², ‖v‖² ≤ α`, has `‖T x‖² ≤ σ² α² M² ‖x‖²`.
-/

namespace P5

open Reg Matrix

section

variable {m n : Type} [Fintype m] [Fintype n]

theorem normSq_nonneg (v : m → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem norm_add3_sq (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le a b])
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

theorem normSq_add3 (u v w : m → ℂ) :
    normSq (u + v + w) ≤ 3 * (normSq u + normSq v + normSq w) := by
  unfold normSq
  calc ∑ i, ‖(u + v + w) i‖ ^ 2 ≤ ∑ i, 3 * (‖u i‖ ^ 2 + ‖v i‖ ^ 2 + ‖w i‖ ^ 2) :=
        Finset.sum_le_sum (fun i _ => by simpa using norm_add3_sq (u i) (v i) (w i))
    _ = 3 * (∑ i, ‖u i‖ ^ 2 + ∑ i, ‖v i‖ ^ 2 + ∑ i, ‖w i‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]

theorem isBound_add3 (A1 A2 A3 : Matrix m n ℂ) (β : ℝ) (hβ : 0 ≤ β)
    (h1 : ∀ x, normSq (A1 *ᵥ x) ≤ β ^ 2 * normSq x)
    (h2 : ∀ x, normSq (A2 *ᵥ x) ≤ β ^ 2 * normSq x)
    (h3 : ∀ x, normSq (A3 *ᵥ x) ≤ β ^ 2 * normSq x) :
    IsBound (A1 + A2 + A3) (3 * β) := by
  refine ⟨by positivity, fun x => ?_⟩
  rw [Matrix.add_mulVec, Matrix.add_mulVec]
  have e1 := h1 x
  have e2 := h2 x
  have e3 := h3 x
  calc normSq (A1 *ᵥ x + A2 *ᵥ x + A3 *ᵥ x)
      ≤ 3 * (normSq (A1 *ᵥ x) + normSq (A2 *ᵥ x) + normSq (A3 *ᵥ x)) := normSq_add3 _ _ _
    _ ≤ 3 * (β ^ 2 * normSq x + β ^ 2 * normSq x + β ^ 2 * normSq x) := by linarith
    _ = (3 * β) ^ 2 * normSq x := by ring

/-- Block-diagonal bound: entries vanish unless `f s = g t`, and on each class `c` the rows of class `c`
of `A x`, for `x` supported on the columns of class `c`, are bounded. -/
theorem block_bound {κ : Type} [DecidableEq κ] (A : Matrix m n ℂ) (f : m → κ) (g : n → κ)
    (β2 : ℝ) (hβ2 : 0 ≤ β2)
    (hsupp : ∀ s t, A s t ≠ 0 → f s = g t)
    (hblock : ∀ c : κ, ∀ x : n → ℂ, (∀ t, g t ≠ c → x t = 0) →
      ∑ s ∈ Finset.univ.filter (fun s => f s = c), ‖(A *ᵥ x) s‖ ^ 2 ≤ β2 * normSq x) :
    ∀ x : n → ℂ, normSq (A *ᵥ x) ≤ β2 * normSq x := by
  intro x
  let xc : κ → n → ℂ := fun c t => if g t = c then x t else 0
  have key : ∀ s, (A *ᵥ x) s = (A *ᵥ xc (f s)) s := by
    intro s
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : g t = f s
    · simp [xc, h]
    · have h0 : A s t = 0 := by
        by_contra hne
        exact h (hsupp s t hne).symm
      simp [h0]
  have hfib : ∀ c, normSq (xc c) = ∑ t, if g t = c then ‖x t‖ ^ 2 else 0 := by
    intro c
    unfold normSq
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : g t = c <;> simp [xc, h]
  have hsum : ∑ c ∈ Finset.univ.image f, (∑ t, if g t = c then ‖x t‖ ^ 2 else 0) ≤ normSq x := by
    rw [Finset.sum_comm]
    unfold normSq
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_refl _
    · exact sq_nonneg _
  calc normSq (A *ᵥ x) = ∑ s, ‖(A *ᵥ x) s‖ ^ 2 := rfl
    _ = ∑ c ∈ Finset.univ.image f,
          ∑ s ∈ Finset.univ.filter (fun s => f s = c), ‖(A *ᵥ x) s‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to
          (fun s _ => Finset.mem_image_of_mem f (Finset.mem_univ s)) _).symm
    _ = ∑ c ∈ Finset.univ.image f,
          ∑ s ∈ Finset.univ.filter (fun s => f s = c), ‖(A *ᵥ xc c) s‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun s hs => ?_))
        rw [key s, (Finset.mem_filter.1 hs).2]
    _ ≤ ∑ c ∈ Finset.univ.image f, β2 * normSq (xc c) := by
        refine Finset.sum_le_sum (fun c _ => hblock c (xc c) (fun t ht => ?_))
        simp [xc, ht]
    _ = β2 * ∑ c ∈ Finset.univ.image f, (∑ t, if g t = c then ‖x t‖ ^ 2 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [hfib c]
    _ ≤ β2 * normSq x := mul_le_mul_of_nonneg_left hsum hβ2

end

/-- Sum over an injective image is at most the full sum of a nonnegative function. -/
theorem sum_comp_le {R ι : Type} [Fintype R] [Fintype ι] [DecidableEq ι] (φ : R → ι)
    (hφ : Function.Injective φ) (h : ι → ℝ) (h0 : ∀ i, 0 ≤ h i) :
    ∑ r, h (φ r) ≤ ∑ i, h i := by
  rw [← Finset.sum_image (fun a _ b _ hab => hφ hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i)

/-- Compression of a bounded matrix along injective maps, with multipliers. -/
theorem compress_bound {ι R C : Type} [Fintype ι] [Fintype R] [Fintype C] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (M : ℝ) (hE : IsBound E M)
    (φr : R → ι) (hφr : Function.Injective φr) (φc : C → ι) (hφc : Function.Injective φc)
    (u : R → ℂ) (v : C → ℂ) (α σ : ℝ) (hα : 0 ≤ α) (hu : ∀ r, ‖u r‖ ^ 2 ≤ α)
    (hv : ∀ c, ‖v c‖ ^ 2 ≤ α) (x : C → ℂ) :
    ∑ r, ‖∑ c, (σ : ℂ) * u r * v c * E (φr r) (φc c) * x c‖ ^ 2 ≤
      σ ^ 2 * α ^ 2 * M ^ 2 * ∑ c, ‖x c‖ ^ 2 := by
  let x' : ι → ℂ := fun i => ∑ c, if φc c = i then v c * x c else 0
  have hEx : ∀ r, ∑ c, (σ : ℂ) * u r * v c * E (φr r) (φc c) * x c =
      (σ : ℂ) * u r * (E *ᵥ x') (φr r) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, x', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_eq_single (φc c)]
    · simp only [if_true]
      ring
    · intro j _ hj
      have : φc c ≠ j := Ne.symm hj
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : ∀ c, x' (φc c) = v c * x c := by
    intro c
    simp only [x']
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [hφc.ne hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h0 : ∀ i, i ∉ Finset.univ.image φc → x' i = 0 := by
    intro i hi
    simp only [x']
    refine Finset.sum_eq_zero (fun c _ => ?_)
    have : φc c ≠ i := fun h => hi (h ▸ Finset.mem_image_of_mem φc (Finset.mem_univ c))
    simp [this]
  have hx'n : normSq x' = ∑ c, ‖v c * x c‖ ^ 2 := by
    unfold normSq
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φc))
      (fun i _ hi => by rw [h0 i hi]; simp)]
    rw [Finset.sum_image (fun a _ b _ hab => hφc hab)]
    simp only [h1]
  have hx'b : normSq x' ≤ α * ∑ c, ‖x c‖ ^ 2 := by
    rw [hx'n, Finset.mul_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hv c) (sq_nonneg _)
  have hEb : normSq (E *ᵥ x') ≤ M ^ 2 * normSq x' := hE.2 x'
  have hσ : ‖(σ : ℂ)‖ ^ 2 = σ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrow : ∑ r, ‖(E *ᵥ x') (φr r)‖ ^ 2 ≤ normSq (E *ᵥ x') :=
    sum_comp_le φr hφr (fun i => ‖(E *ᵥ x') i‖ ^ 2) (fun i => sq_nonneg _)
  calc ∑ r, ‖∑ c, (σ : ℂ) * u r * v c * E (φr r) (φc c) * x c‖ ^ 2
      = ∑ r, σ ^ 2 * (‖u r‖ ^ 2 * ‖(E *ᵥ x') (φr r)‖ ^ 2) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hEx r, norm_mul, norm_mul, mul_pow, mul_pow, hσ]
        ring
    _ ≤ ∑ r, σ ^ 2 * (α * ‖(E *ᵥ x') (φr r)‖ ^ 2) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hu r) (sq_nonneg _)) (sq_nonneg _)
    _ = σ ^ 2 * α * ∑ r, ‖(E *ᵥ x') (φr r)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        ring
    _ ≤ σ ^ 2 * α * normSq (E *ᵥ x') :=
        mul_le_mul_of_nonneg_left hrow (mul_nonneg (sq_nonneg _) hα)
    _ ≤ σ ^ 2 * α * (M ^ 2 * (α * ∑ c, ‖x c‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hEb.trans ?_) (mul_nonneg (sq_nonneg _) hα)
        exact mul_le_mul_of_nonneg_left hx'b (sq_nonneg _)
    _ = σ ^ 2 * α ^ 2 * M ^ 2 * ∑ c, ‖x c‖ ^ 2 := by ring

end P5
