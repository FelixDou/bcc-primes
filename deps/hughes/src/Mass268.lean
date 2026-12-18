import Kernel268
import Choices268
namespace Dirty.P268
open Reg Count
noncomputable section
open Classical

theorem n_site (X : Data) (p : Site X) : n (setup X) p = val p + 1 := by
  haveI : NeZero p.2.1 := ⟨(Finset.mem_filter.1 p.2.2).2.ne_zero⟩
  change Fintype.card (Option (ZMod p.2.1)) = p.2.1 + 1
  rw [Fintype.card_option, ZMod.card]

theorem nu_nonneg (X : Data) (p : Site X) : 0 ≤ nu (setup X) p := by
  unfold nu
  exact inv_nonneg.2 (mul_nonneg (V_nonneg X _) (Nat.cast_nonneg _))

theorem band_nu_mass (X : Data) (i : Fin (setup X).K) :
    ∑ p : {p : (setup X).S // (setup X).band p = i}, nu (setup X) p.1 ≤ 1 := by
  let e : {p : (setup X).S // (setup X).band p = i} ≃ {p : ℕ // p ∈ P X i} :=
    { toFun := fun p => by
        rcases p with ⟨⟨j, q⟩, hj⟩
        change j = i at hj
        subst j
        exact q
      invFun := fun p => ⟨⟨i, p⟩, rfl⟩
      left_inv := by rintro ⟨⟨j, q⟩, hj⟩; change j = i at hj; subst j; rfl
      right_inv := by intro p; rfl }
  have he : (∑ p : {p : (setup X).S // (setup X).band p = i}, nu (setup X) p.1) =
      ∑ p : {p : ℕ // p ∈ P X i}, (Vb X i * ((p.1 : ℝ) + 1))⁻¹ := by
    symm
    apply Fintype.sum_equiv e.symm
    intro p
    change (Vb X i * ((p.1 : ℝ) + 1))⁻¹ = nu (setup X) ⟨i, p⟩
    change (Vb X i * ((p.1 : ℝ) + 1))⁻¹ =
      (Vb X i * (n (setup X) ⟨i, p⟩ : ℝ))⁻¹
    erw [n_site X ⟨i, p⟩]
    simp only [val, Nat.cast_add, Nat.cast_one]
  rw [he, ← Finset.sum_subtype (P X i) (by simp) (fun p : ℕ => (Vb X i * ((p : ℝ) + 1))⁻¹)]
  by_cases hz : Vb X i = 0
  · simp [hz]
  have hv : 0 < Vb X i := lt_of_le_of_ne (V_nonneg X i) (Ne.symm hz)
  calc ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹
      ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hp).2.pos
        rw [mul_inv]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hv.le)
        simpa [one_div] using (inv_le_inv₀ (by positivity : (0 : ℝ) < p + 1) hp0).2 (by linarith)
    _ = (Vb X i)⁻¹ * Vb X i := by rw [← Finset.mul_sum]; rfl
    _ = 1 := inv_mul_cancel₀ hz

theorem choice_mass (X : Data) :
    ∑ b : BandChoice (setup X), ∏ i, nu (setup X) (b i).1 ≤ 1 := by
  rw [← Fintype.prod_sum (fun i (p : {p : (setup X).S // (setup X).band p = i}) => nu (setup X) p.1)]
  apply Finset.prod_le_one₀
  · intro i _
    exact Finset.sum_nonneg (fun p _ => nu_nonneg X p.1)
  · intro i _
    exact band_nu_mass X i

theorem arrive_weight (D : Setup) (s t : State D) (h : Joined D s t) :
    ∏ p ∈ grp s \ grp t, nu D p = ∏ i, nu D (arrive D s t h i).1 := by
  rw [diff_eq D s t h]
  rw [Finset.prod_image]
  intro i _ j _ hij
  have hi := (arrive D s t h i).2
  have hj := (arrive D s t h j).2
  change (arrive D s t h i).1 = (arrive D s t h j).1 at hij
  exact hi.symm.trans ((congrArg D.band hij).trans hj)
end
end Dirty.P268
