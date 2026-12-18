import LocBlocks557

namespace Loc557
open Matrix
open scoped BigOperators ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diag_re_nonneg (M : Matrix ι ι ℂ) (R : ℕ) (x : ι) :
    0 ≤ (((M * Mᴴ) ^ R) x x).re :=
  (Complex.nonneg_iff.mp ((Matrix.posSemidef_self_mul_conjTranspose M).pow R).diag_nonneg).1

theorem tr_nonneg (blk : ι → ℤ) (j : ℤ) (M : Matrix ι ι ℂ) (R : ℕ) :
    0 ≤ tr blk j ((M * Mᴴ) ^ R) :=
  Finset.sum_nonneg (fun x _ => diag_re_nonneg M R x)

theorem cut_sq_bound (blk : ι → ℤ) (j : ℤ) (f : ι → ℂ) (S Nb : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ S)
    (hNb : ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) ≤ Nb) :
    (∑ x ∈ Finset.univ.filter (fun x => blk x = j), ‖cut blk j f x‖ ^ 2) ≤ Nb * S ^ 2 := by
  classical
  calc
    _ ≤ ∑ _x ∈ Finset.univ.filter (fun x => blk x = j), S ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      simp only [cut, he, ite_true]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    _ = ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) * S ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hNb (sq_nonneg _)

theorem per_block (hE : Engine.H) (blk : ι → ℤ) (j : ℤ) (W R : ℕ)
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (S Nb : ℝ) (hR : 1 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ S)
    (hNb : ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) ≤ Nb) :
    ‖star (cut blk j f) ⬝ᵥ (M *ᵥ near blk W j f)‖ ≤
      Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        tr blk j ((M * Mᴴ) ^ R) ^ (1 / (2 * (R : ℝ))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) := by
  classical
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have h := hE.1 ι M (cut blk j f) (near blk W j f) R hR
  have hm := h.2.2.1 (Finset.univ.filter (fun x => blk x = j)) (cut_supported blk j f)
  have ht := tr_nonneg blk j M R
  have hm' : (star (cut blk j f) ⬝ᵥ (((M * Mᴴ) ^ R) *ᵥ cut blk j f)).re ≤
      tr blk j ((M * Mᴴ) ^ R) * (Nb * S ^ 2) :=
    hm.trans (mul_le_mul_of_nonneg_left (cut_sq_bound blk j f S Nb hf hNb) ht)
  have he : (1 - 1 / (R : ℝ)) / 2 = ((R : ℝ) - 1) / (2 * (R : ℝ)) := by
    field_simp
    <;> ring
  have hNb0 : 0 ≤ Nb := le_trans (Nat.cast_nonneg _) hNb
  calc
    _ ≤ _ := h.2.1
    _ = Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (star (cut blk j f) ⬝ᵥ (((M * Mᴴ) ^ R) *ᵥ cut blk j f)).re ^
          (1 / (2 * (R : ℝ))) := by rw [Real.sqrt_eq_rpow, he]
    _ ≤ Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (tr blk j ((M * Mᴴ) ^ R) * (Nb * S ^ 2)) ^ (1 / (2 * (R : ℝ))) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow h.2.2.2.2.1 hm' (by positivity)
      · exact mul_nonneg (Real.rpow_nonneg (ns_nonneg _) _) (Real.rpow_nonneg (ns_nonneg _) _)
    _ = _ := by rw [Real.mul_rpow ht (mul_nonneg hNb0 (sq_nonneg _))]; ring

theorem raw_estimate (hE : Engine.H) (hHol : EnginePairPlan.Hol)
    (blk : ι → ℤ) (W R : ℕ) (M : Matrix ι ι ℂ) (f : ι → ℂ) (S Nb : ℝ)
    (hR : 1 ≤ R) (hband : ∀ x y, M x y ≠ 0 → |blk x - blk y| ≤ (W : ℤ))
    (hf : ∀ x, ‖f x‖ ≤ S)
    (hNb : ∀ j : ℤ, ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) ≤ Nb) :
    ‖star f ⬝ᵥ (M *ᵥ f)‖ ≤
      Real.sqrt (2 * (W : ℝ) + 1) * Reg.normSq f ^ (1 - 1 / (2 * (R : ℝ))) *
        (∑ x, (((M * Mᴴ) ^ R) x x).re) ^ (1 / (2 * (R : ℝ))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) := by
  classical
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR1 : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hn := ns_nonneg f
  have hN : 0 ≤ 2 * (W : ℝ) + 1 := by positivity
  have hNb0 : 0 ≤ Nb := le_trans (Nat.cast_nonneg _) (hNb 0)
  have hD : 0 ≤ Nb * S ^ 2 := mul_nonneg hNb0 (sq_nonneg _)
  have hT : 0 ≤ ∑ x, (((M * Mᴴ) ^ R) x x).re :=
    Finset.sum_nonneg (fun x _ => diag_re_nonneg M R x)
  have hp : 0 ≤ ((R : ℝ) - 1) / (2 * (R : ℝ)) := by positivity
  have hhol := hHol (blocks blk) (fun j => Reg.normSq (near blk W j f))
    (fun j => Reg.normSq (cut blk j f)) (fun j => tr blk j ((M * Mᴴ) ^ R)) R hR
    (fun j _ => ns_nonneg _) (fun j _ => ns_nonneg _) (fun j _ => tr_nonneg blk j M R)
  rw [sum_cut, sum_tr] at hhol
  calc
    _ = ‖∑ j ∈ blocks blk, star (cut blk j f) ⬝ᵥ (M *ᵥ near blk W j f)‖ := by
      rw [pairing_decomp blk W M f hband]
    _ ≤ ∑ j ∈ blocks blk, ‖star (cut blk j f) ⬝ᵥ (M *ᵥ near blk W j f)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ blocks blk,
        (Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        tr blk j ((M * Mᴴ) ^ R) ^ (1 / (2 * (R : ℝ))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ)))) :=
      Finset.sum_le_sum (fun j _ => per_block hE blk j W R M f S Nb hR hf (hNb j))
    _ = (∑ j ∈ blocks blk,
        Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        tr blk j ((M * Mᴴ) ^ R) ^ (1 / (2 * (R : ℝ)))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ j ∈ blocks blk, Reg.normSq (near blk W j f)) ^ (1 / 2 : ℝ) *
        Reg.normSq f ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (∑ x, (((M * Mᴴ) ^ R) x x).re) ^ (1 / (2 * (R : ℝ)))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) :=
      mul_le_mul_of_nonneg_right hhol (Real.rpow_nonneg hD _)
    _ ≤ (((2 * (W : ℝ) + 1) * Reg.normSq f) ^ (1 / 2 : ℝ) *
        Reg.normSq f ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (∑ x, (((M * Mᴴ) ^ R) x x).re) ^ (1 / (2 * (R : ℝ)))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hT _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn _)
      exact Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => ns_nonneg _)) (sum_near blk W f) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow hN hn, Real.sqrt_eq_rpow]
      have he : (1 / 2 : ℝ) + ((R : ℝ) - 1) / (2 * (R : ℝ)) = 1 - 1 / (2 * (R : ℝ)) := by
        field_simp
        <;> ring
      rw [← he, Real.rpow_add_of_nonneg hn (by norm_num) hp]
      ring

end Loc557
