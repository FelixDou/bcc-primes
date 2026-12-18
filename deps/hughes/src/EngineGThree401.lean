import EngineG

/-!
# Facts about the frozen setups `k0`, `noList`, `three` of EngineG.lean, for `GPins` and `GNonVac`

* `isBound_frob`: every complex matrix is bounded by its Frobenius norm (Cauchy–Schwarz per row).
* On `three` (one band of three sites, one line per site, one position, `V = 3`): `Ω` and `Π_ω`
 are trivial, `u_{ω,G01} = C · δ_{s0}` for the state `s0 = (root, G01)`, so
 `M_R^{(G01)}(A) = C² ((A A^*)^R)_{s0 s0}`; for `A = i • Aoff` and `R = 1` this is
 `(2/9) · 2 = 4/9`.
-/

namespace EngineGThree401

open Reg Matrix Engine EngineG

/-! ### A bound for every matrix -/

theorem isBound_frob {m k : Type} [Fintype m] [Fintype k] (M : Matrix m k ℂ) :
    IsBound M (Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2)) := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rw [Real.sq_sqrt h0]
  unfold normSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h1 : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  calc ‖(M *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j, ‖M i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-! ### Finite facts, by kernel evaluation -/

theorem filter_k0 : Finset.univ.filter (IsG k0) = {∅} := by decide +kernel

theorem filter_noList : Finset.univ.filter (IsG noList) = ∅ := by decide +kernel

theorem card_omega_three : Fintype.card (Omega three) = 1 := by decide +kernel

theorem card_lists_three : (Finset.univ.filter (IsG three)).card = 3 := by decide +kernel

theorem isG_G01 : IsG three G01 := by decide +kernel

theorem card_state_three : Fintype.card (State three) = 3 := by decide +kernel

theorem joined_three : ∀ s t : State three, s ≠ t → Reg.Joined three s t := by
  unfold Reg.Joined
  decide +kernel

theorem n_three : ∀ p : three.S, n three p = 1 := by decide +kernel

theorem card_S_three : Fintype.card three.S = 3 := by decide +kernel

/-! ### `C` on `three` -/

theorem C_three_sq : C three ^ 2 = 2 / 9 := by
  unfold C
  show (∏ _i : Fin 1, Real.sqrt (((3 : ℝ) ^ (1 + 1))⁻¹ * ((1 + 1).factorial : ℝ))) ^ 2 = 2 / 9
  rw [Fin.prod_univ_one, Real.sq_sqrt (by positivity)]
  norm_num [Nat.factorial]

/-! ### The moment of the list `G01` on `three` -/

/-- The state `(root, G01)` of `three`. -/
def s0 : State three := ⟨(three.root, G01), isG_G01⟩

theorem fin1_eq (a b : Fin 1) : a = b := Subsingleton.elim a b

theorem state_eq (s : State three) (h : grp s = G01) : s = s0 := by
  apply Subtype.ext
  apply Prod.ext
  · exact fin1_eq _ _
  · exact h

theorem piOm_three (ω : Omega three) : PiOm three ω = 1 := by
  unfold PiOm
  rw [← Matrix.diagonal_one]
  congr 1
  funext s
  rw [if_pos]
  intro p _
  exact fin1_eq _ _

theorem aom_three (A : Matrix (State three) (State three) ℂ) (ω : Omega three) :
    Aom three A ω = A := by
  unfold Aom
  rw [piOm_three, Matrix.one_mul, Matrix.mul_one]

theorem uomG_three (ω : Omega three) :
    uomG three ω G01 = (C three : ℂ) • Pi.single s0 (1 : ℂ) := by
  unfold uomG
  rw [Finset.sum_eq_single s0]
  · rw [if_pos ⟨fin1_eq _ _, rfl⟩, piOm_three, Matrix.one_mulVec]
  · intro s _ hs
    rw [if_neg]
    intro h
    exact hs (state_eq s h.2)
  · intro h
    exact absurd (Finset.mem_univ s0) h

theorem quad_single {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (c : ℂ) (i : ι) :
    star (c • Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ (c • Pi.single i 1)) = star c * c * M i i := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one]
      ring
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem momentG_three (A : Matrix (State three) (State three) ℂ) (R : ℕ) :
    momentG three A R G01 = star (C three : ℂ) * (C three : ℂ) * ((A * Aᴴ) ^ R) s0 s0 := by
  unfold momentG
  simp only [uomG_three, aom_three, quad_single]
  rw [Finset.sum_const, Finset.card_univ, card_omega_three]
  simp only [Nat.cast_one, inv_one, one_smul, one_mul]

theorem sum_off : ∑ t : State three, (if s0 = t then (0 : ℂ) else 1) = 2 := by
  have h : ∀ t : State three,
      (if s0 = t then (0 : ℂ) else 1) = 1 - (if s0 = t then 1 else 0) := by
    intro t
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun t _ => h t), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, card_state_three, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  norm_num

theorem momentG_value : momentG three (Complex.I • Aoff) 1 G01 = 4 / 9 := by
  rw [momentG_three, pow_one]
  have hC : star (C three : ℂ) * (C three : ℂ) = 2 / 9 := by
    rw [show star (C three : ℂ) = (C three : ℂ) from Complex.conj_ofReal _,
      ← Complex.ofReal_mul, ← pow_two, C_three_sq]
    push_cast
    ring
  have hd : ((Complex.I • Aoff) * (Complex.I • Aoff)ᴴ) s0 s0 = 2 := by
    rw [Matrix.mul_apply, ← sum_off]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : s0 = t
    · have ha : Aoff s0 t = 0 := by
        simp only [Aoff, if_pos h]
      rw [ha, if_pos h, mul_zero, zero_mul]
    · have ha : Aoff s0 t = 1 := by
        simp only [Aoff, if_neg h]
      rw [ha, if_neg h, mul_one, show star Complex.I = -Complex.I from Complex.conj_I,
        mul_neg, Complex.I_mul_I, neg_neg]
  rw [hC, hd]
  norm_num

end EngineGThree401
