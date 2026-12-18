import DirtyDefs

/-! Prototype. Mass accounting of lines 807-808:
`∏_{i∈I} V_i⁻¹ ≤ max(1,v₀⁻¹)^K` (uses `V_i ≥ v₀ > 0`), `e^{-w_{i*}/4} ≤ f^{-1/4}` (uses `w ≥ log f`,
`f ≥ 1`), the `ν`-mass of all `T_f`-tuples is `≤ 1` and of the exceptional ones is `≤ e^{-w/4}`. -/

namespace Dirty
namespace RawProto

open Reg Count

theorem vprod_le (X : Data) (v0 : ℝ) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (I : Finset (Fin X.K)) : ∏ i ∈ I, (Vb X i)⁻¹ ≤ (max 1 v0⁻¹) ^ X.K := by
  calc ∏ i ∈ I, (Vb X i)⁻¹ ≤ ∏ _i ∈ I, max 1 v0⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => inv_nonneg.2 (hv0.le.trans (hV i)))
          (fun i _ => (inv_anti₀ hv0 (hV i)).trans (le_max_right _ _))
    _ = (max 1 v0⁻¹) ^ I.card := Finset.prod_const _
    _ ≤ (max 1 v0⁻¹) ^ X.K := pow_le_pow_right₀ (le_max_left _ _)
        (by simpa using Finset.card_le_univ I)

theorem exp_le_rpow (f w : ℝ) (hf : 1 ≤ f) (hw : Real.log f ≤ w) :
    Real.exp (-w / 4) ≤ f ^ (-(1 / 4 : ℝ)) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  exact Real.exp_le_exp.2 (by linarith)

theorem nu_le (X : Data) (hV : ∀ i, 0 < Vb X i) (i : Fin X.K) (p : ℕ) (hp : 0 < p) :
    (Vb X i * ((p : ℝ) + 1))⁻¹ ≤ ((p : ℝ) * Vb X i)⁻¹ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply inv_anti₀ (mul_pos hp' (hV i))
  nlinarith [hV i]

theorem band_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (i : Fin X.K) :
    ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹ ≤ 1 := by
  calc ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹ ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.pos
        calc (Vb X i * ((p : ℝ) + 1))⁻¹ ≤ ((p : ℝ) * Vb X i)⁻¹ := nu_le X hV i p hp0
          _ = (Vb X i)⁻¹ * (1 / (p : ℝ)) := by rw [mul_inv, one_div, mul_comm]
    _ = (Vb X i)⁻¹ * Vb X i := by rw [← Finset.mul_sum]; rfl
    _ = 1 := inv_mul_cancel₀ (hV i).ne'

theorem tot_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (I : Finset (Fin X.K)) :
    ∑ x ∈ TfTuples X I, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
      (Vb X i * ((x i : ℝ) + 1))⁻¹ ≤ 1 := by
  have hrw : ∀ x : Fin X.K → ℕ, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
      (Vb X i * ((x i : ℝ) + 1))⁻¹ =
      ∏ i, (fun i (j : ℕ) => if i ∈ I then (1 : ℝ) else (Vb X i * ((j : ℝ) + 1))⁻¹) i (x i) := by
    intro x
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ I <;> simp [h]
  simp_rw [hrw]
  unfold TfTuples
  have key := Finset.prod_univ_sum (fun i => if i ∈ I then ({1} : Finset ℕ) else P X i)
    (fun i (j : ℕ) => if i ∈ I then (1 : ℝ) else (Vb X i * ((j : ℝ) + 1))⁻¹)
  rw [← key]
  apply Finset.prod_le_one₀
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases h : i ∈ I
    · simp [h]
    · simp only [h, ite_false]; exact inv_nonneg.2 (mul_nonneg (hV i).le (by positivity))
  · intro i _
    by_cases h : i ∈ I
    · simp [h]
    · simpa [h] using band_mass X hV i

theorem exc_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (I : Finset (Fin X.K))
    (E : Finset (Fin X.K → ℕ)) (hE : E ⊆ TfTuples X I) :
    ∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), (Vb X i * ((x i : ℝ) + 1))⁻¹ ≤
      ∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹ := by
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.prod_le_prod₀
  · intro i _; exact inv_nonneg.2 (mul_nonneg (hV i).le (by positivity))
  · intro i hi
    have hxi : x i ∈ P X i := by
      have := Fintype.mem_piFinset.1 (hE hx) i
      simpa [(Finset.mem_filter.1 hi).2] using this
    exact nu_le X hV i (x i) (Finset.mem_filter.1 hxi).2.pos

end RawProto
end Dirty
