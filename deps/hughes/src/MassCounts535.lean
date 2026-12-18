import RootEdgeMassEnvelope487
import RegNormBand249
import RegNormFactor249

set_option backward.isDefEq.respectTransparency false
namespace MassCounts535
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

noncomputable def S (X : Data) (i : Fin X.K) : Finset (Site X) :=
  univ.filter (fun q => q.1 = i)

theorem band_sum (X : Data) (i : Fin X.K) (f : ℕ → ℝ) :
    ∑ q ∈ S X i, f (Dirty.val q) = ∑ p ∈ P X i, f p := by
  apply sum_bij (fun q _ => Dirty.val q)
  · intro q hq
    have hi := (mem_filter.mp hq).2
    rcases q with ⟨j,p,hp⟩
    dsimp at hi ⊢
    subst j
    exact hp
  · intro q hq r hr he
    have hq' := (mem_filter.mp hq).2
    have hr' := (mem_filter.mp hr).2
    rcases q with ⟨j,⟨p,hp⟩⟩
    rcases r with ⟨j',⟨p',hp'⟩⟩
    dsimp [Dirty.val] at he
    dsimp at hq' hr'
    subst j
    subst j'
    subst p'
    rfl
  · intro p hp
    exact ⟨⟨i,⟨p,hp⟩⟩, by simp [S], rfl⟩
  · intro q _
    rfl

theorem V_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  exact sum_nonneg (fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem C_sq (X : Data) : C (setup X)^2 =
    ∏ i : Fin X.K, ((Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ)) := by
  unfold C
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  apply Real.sq_sqrt
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _)) (Nat.cast_nonneg _)


theorem lists_factor (X : Data) :
    ((lists X).card : ℝ) = ∏ i : Fin X.K, (((S X i).powersetCard (X.J+1)).card : ℝ) := by
  have hh := Reg.Norm249.sum_isG_prod (setup X) (fun _ _ => (1:ℝ))
  simpa [lists, S, Dirty.setup] using hh

theorem full_count (X : Data) (c : ℝ)
    (hr : ∀ i : Fin X.K, ((P X i).card : ℝ) / Vb X i ≤ Real.exp (c * X.w i)) :
    C (setup X)^2 * ((lists X).card : ℝ) ≤ Real.exp (((X.J:ℝ)+1) * H X c) := by
  rw [C_sq, lists_factor, ← prod_mul_distrib]
  calc (∏ i : Fin X.K, (Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ) *
      (((S X i).powersetCard (X.J+1)).card : ℝ))
      ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) ^ (X.J+1) := by
        apply prod_le_prod₀
        · intro i _
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        · intro i _
          have hf := Reg.Norm249.factorial_mul_esymm_le (fun _ : Site X => (1:ℝ))
            (S X i) (fun _ _ => by norm_num) (X.J+1)
          simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at hf
          have he : ((S X i).card : ℝ) = ((P X i).card : ℝ) := by
            simpa using band_sum X i (fun _ => (1:ℝ))
          rw [he] at hf
          calc (Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ) *
              (((S X i).powersetCard (X.J+1)).card : ℝ)
              ≤ (Vb X i ^ (X.J+1))⁻¹ * ((P X i).card : ℝ) ^ (X.J+1) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _))
            _ = (((P X i).card : ℝ) / Vb X i) ^ (X.J+1) := by
              rw [div_pow, div_eq_mul_inv, mul_comm]
            _ ≤ Real.exp (c * X.w i) ^ (X.J+1) :=
              pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (V_nonneg X i)) (hr i) _
    _ = Real.exp (((X.J:ℝ)+1) * H X c) := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      simp only [Nat.cast_add, Nat.cast_one]
      rw [H, mul_sum]

end MassCounts535
