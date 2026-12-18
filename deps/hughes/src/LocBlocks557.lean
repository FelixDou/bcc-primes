import PairLoc
import PairH
import PairHolder

namespace Loc557
open Matrix
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cut (blk : ι → ℤ) (j : ℤ) (f : ι → ℂ) : ι → ℂ :=
  fun x => if blk x = j then f x else 0
noncomputable def near (blk : ι → ℤ) (W : ℕ) (j : ℤ) (f : ι → ℂ) : ι → ℂ :=
  fun x => if |j - blk x| ≤ (W : ℤ) then f x else 0
noncomputable def blocks (blk : ι → ℤ) : Finset ℤ := Finset.univ.image blk
noncomputable def tr (blk : ι → ℤ) (j : ℤ) (D : Matrix ι ι ℂ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => blk x = j), (D x x).re

theorem ns_nonneg (f : ι → ℂ) : 0 ≤ Reg.normSq f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sum_fibers {α : Type*} [AddCommMonoid α] (blk : ι → ℤ) (v : ι → α) :
    ∑ j ∈ blocks blk, ∑ x, (if blk x = j then v x else 0) = ∑ x, v x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (blk x)]
  · simp
  · intro j _ h
    exact if_neg (Ne.symm h)
  · intro hn
    exact False.elim (hn (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩))

theorem sum_cut (blk : ι → ℤ) (f : ι → ℂ) :
    ∑ j ∈ blocks blk, Reg.normSq (cut blk j f) = Reg.normSq f := by
  classical
  simpa only [Reg.normSq, cut, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow (by decide : 2 ≠ 0)]
    using sum_fibers blk (fun x => ‖f x‖ ^ 2)

theorem sum_tr (blk : ι → ℤ) (D : Matrix ι ι ℂ) :
    ∑ j ∈ blocks blk, tr blk j D = ∑ x, (D x x).re := by
  classical
  simpa only [tr, Finset.sum_filter] using sum_fibers blk (fun x => (D x x).re)

theorem sum_near (blk : ι → ℤ) (W : ℕ) (f : ι → ℂ) :
    ∑ j ∈ blocks blk, Reg.normSq (near blk W j f) ≤ (2 * (W : ℝ) + 1) * Reg.normSq f := by
  classical
  simp only [Reg.normSq, near, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero,
    zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let t := (blocks blk).filter (fun j => |j - blk x| ≤ (W : ℤ))
  have ht : t ⊆ Finset.Icc (blk x - (W : ℤ)) (blk x + (W : ℤ)) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    rw [abs_le] at hj'
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (t.card : ℝ) ≤ 2 * (W : ℝ) + 1 := by
    have h := Finset.card_le_card ht
    have hi : (Finset.Icc (blk x - (W : ℤ)) (blk x + (W : ℤ))).card = 2 * W + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hi] at h
    exact_mod_cast h
  calc
    _ = (t.card : ℝ) * ‖f x‖ ^ 2 := by
      rw [← Finset.sum_filter]
      simp [t]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem cut_supported (blk : ι → ℤ) (j : ℤ) (f : ι → ℂ) (x : ι)
    (hx : x ∉ Finset.univ.filter (fun x => blk x = j)) : cut blk j f x = 0 := by
  classical
  simpa [cut] using (if_neg (show blk x ≠ j by simpa using hx) :
    (if blk x = j then f x else 0) = 0)

theorem pairing_decomp (blk : ι → ℤ) (W : ℕ) (M : Matrix ι ι ℂ) (f : ι → ℂ)
    (hband : ∀ x y, M x y ≠ 0 → |blk x - blk y| ≤ (W : ℤ)) :
    star f ⬝ᵥ (M *ᵥ f) =
      ∑ j ∈ blocks blk, star (cut blk j f) ⬝ᵥ (M *ᵥ near blk W j f) := by
  classical
  symm
  calc
    _ = ∑ j ∈ blocks blk, ∑ x, if blk x = j then star (f x) * (M *ᵥ f) x else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : blk x = j
      · simp only [Pi.star_apply, cut, hx, if_true]
        congr 1
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : |j - blk y| ≤ (W : ℤ)
        · simp [near, hy]
        · have hz : M x y = 0 := by
            by_contra hn
            exact hy (hx ▸ hband x y hn)
          simp [near, hy, hz]
      · simp [cut, hx]
    _ = _ := sum_fibers blk _

end Loc557
