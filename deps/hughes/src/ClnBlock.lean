import ClnBasic

/-!
# Toolkit for lem:clean: block-diagonal and block-banded matrices (G1b, G1c)

Blocks are described by key functions `r` on rows and `s` on columns (no sigma types): the block at
`(b, b')` is the submatrix on `{i // r i = b} × {j // s j = b'}`.

* `isBound_of_blocks` (G1b): if `M i j = 0` unless `r i = s j`, and every diagonal block is bounded
 by `c ≥ 0`, then `M` is bounded by `c`. The key type `β` is arbitrary (no `Fintype` needed).
* `isBound_of_band` (G1c): integer keys; if `M i j = 0` unless `|s j - r i| ≤ w`, and every block
 `(b, b')` is bounded by `c ≥ 0`, then `M` is bounded by `(2w+1) c`.
-/

namespace Cln

open Matrix Reg

/-- The block of `M` at `(b, b')` for the keys `r`, `s`. -/
def blk {m k β : Type} (M : Matrix m k ℂ) (r : m → β) (s : k → β) (b b' : β) :
    Matrix {i // r i = b} {j // s j = b'} ℂ :=
  M.submatrix (fun i => i.1) (fun j => j.1)

/-- (G1b) Block-diagonal matrices. -/
theorem isBound_of_blocks {m k β : Type} [Fintype m] [Fintype k] [DecidableEq β]
    (M : Matrix m k ℂ) (r : m → β) (s : k → β) {c : ℝ} (hc : 0 ≤ c)
    (hsupp : ∀ i j, r i ≠ s j → M i j = 0)
    (hblk : ∀ b, IsBound (blk M r s b b) c) : IsBound M c := by
  classical
  refine ⟨hc, fun x => ?_⟩
  set T : Finset β := Finset.univ.image r ∪ Finset.univ.image s with hT
  -- the rows over the fibre `r = b` see only the columns in the fibre `s = b`
  have hrow : ∀ b (i : {i // r i = b}), (M *ᵥ x) i.1 =
      (blk M r s b b *ᵥ (fun j : {j // s j = b} => x j.1)) i := by
    intro b i
    simp only [Matrix.mulVec, dotProduct, blk, Matrix.submatrix_apply]
    rw [← Finset.sum_filter_of_ne (p := fun j => s j = b)]
    · exact Finset.sum_subtype (p := fun j => s j = b) _ (fun j => by simp) (fun j => M i.1 j * x j)
    · intro j _ hne
      by_contra hsj
      apply hne
      rw [hsupp i.1 j (by rw [i.2]; exact Ne.symm hsj), zero_mul]
  have hfib_r : ∀ i ∈ (Finset.univ : Finset m), r i ∈ T := fun i _ =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
  have hfib_s : ∀ j ∈ (Finset.univ : Finset k), s j ∈ T := fun j _ =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem s (Finset.mem_univ j))
  have hblock : ∀ b, ∑ i ∈ Finset.univ.filter (fun i => r i = b), ‖(M *ᵥ x) i‖ ^ 2 ≤
      c ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => s j = b), ‖x j‖ ^ 2 := by
    intro b
    rw [Finset.sum_subtype (p := fun i => r i = b) _ (fun i => by simp) (fun i => ‖(M *ᵥ x) i‖ ^ 2),
      Finset.sum_subtype (p := fun j => s j = b) _ (fun j => by simp) (fun j => ‖x j‖ ^ 2)]
    have h := (hblk b).2 (fun j : {j // s j = b} => x j.1)
    simp only [normSq] at h
    calc ∑ i : {i // r i = b}, ‖(M *ᵥ x) i.1‖ ^ 2
        = ∑ i : {i // r i = b},
            ‖(blk M r s b b *ᵥ (fun j : {j // s j = b} => x j.1)) i‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hrow b i]
      _ ≤ _ := h
  calc normSq (M *ᵥ x) = ∑ b ∈ T, ∑ i ∈ Finset.univ.filter (fun i => r i = b),
        ‖(M *ᵥ x) i‖ ^ 2 := (Finset.sum_fiberwise_of_maps_to hfib_r _).symm
    _ ≤ ∑ b ∈ T, c ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => s j = b), ‖x j‖ ^ 2 :=
        Finset.sum_le_sum (fun b _ => hblock b)
    _ = c ^ 2 * normSq x := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise_of_maps_to hfib_s _

/-- A block of the shifted band piece is a submatrix of a block of `M`. -/
theorem blk_shift_bound {m k : Type} [Fintype m] [Fintype k]
    (M : Matrix m k ℂ) (r s : m → ℤ) (s' : k → ℤ) (δ b : ℤ) {c : ℝ}
    (h : IsBound (blk M r s' (b - δ) b) c) (hrs : ∀ i, s i = r i + δ) :
    IsBound (blk M s s' b b) c := by
  have he : blk M s s' b b = (blk M r s' (b - δ) b).submatrix
      (fun i : {i // s i = b} => (⟨i.1, by have := i.2; rw [hrs] at this; omega⟩ :
        {i // r i = b - δ})) id := by
    ext i j
    rfl
  rw [he]
  refine isBound_submatrix _ h _ _ ?_ Function.injective_id
  intro i i' hii
  apply Subtype.ext
  have := congrArg Subtype.val hii
  exact this

/-- (G1c) Block-banded matrices with integer keys: `(2w+1) c`. -/
theorem isBound_of_band {m k : Type} [Fintype m] [Fintype k]
    (M : Matrix m k ℂ) (r : m → ℤ) (s : k → ℤ) (w : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hsupp : ∀ i j, M i j ≠ 0 → |s j - r i| ≤ w)
    (hblk : ∀ b b', IsBound (blk M r s b b') c) :
    IsBound M ((2 * w + 1) * c) := by
  classical
  -- the diagonal pieces `M_δ`
  set P : ℤ → Matrix m k ℂ := fun δ i j => if s j - r i = δ then M i j else 0 with hP
  have hsum : M = ∑ δ ∈ Finset.Icc (-(w : ℤ)) w, P δ := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [hP]
    rw [Finset.sum_ite_eq]
    by_cases hm : M i j = 0
    · simp [hm]
    · have hb := hsupp i j hm
      rw [if_pos (Finset.mem_Icc.mpr (abs_le.mp hb))]
  have hpiece : ∀ δ, IsBound (P δ) c := by
    intro δ
    refine isBound_of_blocks (P δ) (fun i => r i + δ) s hc ?_ ?_
    · intro i j hne
      simp only [hP]
      rw [if_neg]
      intro h; apply hne; omega
    · intro b
      have hb := blk_shift_bound M r (fun i => r i + δ) s δ b (hblk (b - δ) b) (fun i => rfl)
      have he : blk (P δ) (fun i => r i + δ) s b b = blk M (fun i => r i + δ) s b b := by
        ext i j
        change (if s j.1 - r i.1 = δ then M i.1 j.1 else 0) = M i.1 j.1
        rw [if_pos]
        have h1 : r i.1 + δ = b := i.2
        have h2 : s j.1 = b := j.2
        omega
      rw [he]
      exact hb
  rw [hsum]
  have h := isBound_sum (Finset.Icc (-(w : ℤ)) w) P (fun _ => c) (fun δ _ => hpiece δ)
  have hcard : ∑ _δ ∈ Finset.Icc (-(w : ℤ)) w, c = (2 * w + 1) * c := by
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    congr 1
    have : ((w : ℤ) + 1 - -(w : ℤ)).toNat = 2 * w + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [hcard] at h
  exact h

end Cln
