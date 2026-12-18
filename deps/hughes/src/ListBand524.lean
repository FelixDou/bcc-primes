import RootEdgeListMass487
import RegNormBand249
import RegNormFactor249

set_option backward.isDefEq.respectTransparency false

namespace ListProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

noncomputable def S (X : Data) (i : Fin X.K) : Finset (Site X) :=
  univ.filter (fun q => q.1 = i)

noncomputable def a {X : Data} (q : Site X) : ℝ := ((Dirty.val q : ℝ) + 1)⁻¹

theorem a_nonneg {X : Data} (q : Site X) : 0 ≤ a q := by
  unfold a
  positivity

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

theorem sum_a_le_V (X : Data) (i : Fin X.K) : ∑ q ∈ S X i, a q ≤ Vb X i := by
  rw [show (∑ q ∈ S X i, a q) = ∑ p ∈ P X i, ((p : ℝ) + 1)⁻¹ from (by simpa only [a] using band_sum X i (fun p => ((p : ℝ)+1)⁻¹))]
  apply sum_le_sum
  intro p hp
  have hp0 : (0 : ℝ) < p := by
    exact_mod_cast (mem_filter.mp hp).2.pos
  simpa only [one_div] using (inv_le_inv₀ (by positivity : (0 : ℝ) < p+1) hp0).mpr (by linarith)

theorem band_normalized (X : Data) (i : Fin X.K) :
    0 ≤ Vb X i ∧ ∑ q ∈ S X i, (Vb X i * ((Dirty.val q : ℝ)+1))⁻¹ ≤ 1 := by
  refine ⟨V_nonneg X i, ?_⟩
  simp_rw [mul_inv_rev]
  rw [← sum_mul]
  by_cases h : Vb X i = 0
  · simp [h]
  · calc (∑ q ∈ S X i, a q) * (Vb X i)⁻¹
        ≤ Vb X i * (Vb X i)⁻¹ :=
          mul_le_mul_of_nonneg_right (sum_a_le_V X i) (inv_nonneg.mpr (V_nonneg X i))
      _ = 1 := mul_inv_cancel₀ h

theorem C_sq (X : Data) : C (setup X)^2 =
    ∏ i : Fin X.K, ((Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ)) := by
  unfold C
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  apply Real.sq_sqrt
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _)) (Nat.cast_nonneg _)

theorem full_mass (X : Data) : C (setup X)^2 * ∑ G ∈ lists X, densG X G ≤ 1 := by
  have heq : C (setup X)^2 * ∑ G ∈ lists X, densG X G =
      ∏ i : Fin X.K, ((Vb X i ^ (X.J+1))⁻¹ *
        ((X.J+1).factorial : ℝ) *
          ∑ T ∈ (S X i).powersetCard (X.J+1), ∏ q ∈ T, a q) := by
    rw [C_sq]
    have hfactor : ∀ G : Finset (Site X),
        densG X G = ∏ i : Fin X.K, ∏ q ∈ G.filter (fun q => q.1 = i), a q := by
      intro G
      exact (prod_fiberwise G (fun q : Site X => q.1) a).symm
    simp_rw [hfactor]
    have hh := Reg.Norm249.sum_isG_prod (setup X) (fun _ T => ∏ q ∈ T, a q)
    unfold IsG at hh
    dsimp only [Dirty.setup] at hh
    have hlists : lists X = univ.filter (fun G : Finset (Site X) =>
        ∀ i : Fin X.K, (G.filter (fun q => q.1=i)).card = X.J+1) := by
      ext G
      unfold lists IsG
      dsimp only [Dirty.setup]
      simp only [mem_filter, mem_univ, true_and]
    rw [hlists, hh, ← prod_mul_distrib]
    rfl
  rw [heq]
  apply prod_le_one₀
  · intro i _
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _))
      (Nat.cast_nonneg _)) (sum_nonneg fun T _ => prod_nonneg fun q _ => a_nonneg q)
  · intro i _
    have h := (Reg.Norm249.factorial_mul_esymm_le a (S X i)
      (fun q _ => a_nonneg q) (X.J+1)).trans
      (pow_le_pow_left₀ (sum_nonneg fun q _ => a_nonneg q) (sum_a_le_V X i) (X.J+1))
    by_cases hz : Vb X i = 0
    · simp [hz]
    · have hp : 0 < Vb X i ^ (X.J+1) := pow_pos (lt_of_le_of_ne (V_nonneg X i) (Ne.symm hz)) _
      calc (Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ) *
            (∑ T ∈ (S X i).powersetCard (X.J+1), ∏ q ∈ T, a q)
          = (Vb X i ^ (X.J+1))⁻¹ *
            (((X.J+1).factorial : ℝ) * ∑ T ∈ (S X i).powersetCard (X.J+1), ∏ q ∈ T, a q) := by ring
        _ ≤ (Vb X i ^ (X.J+1))⁻¹ * (Vb X i ^ (X.J+1)) :=
          mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos.mpr hp))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hp)

end ListProof524
