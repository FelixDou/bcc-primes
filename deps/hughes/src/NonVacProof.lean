import MainM1

/-!
Proof of the frozen `MainM1.M1NonVac` (the closed pins and the existential), by direct
evaluation on the four one-or-zero-state setups of MainM1.lean.
-/

open Matrix

namespace MainM1

/-! ### `one` -/

theorem one_card_state : Fintype.card (Reg.State one) = 1 := by decide +kernel

theorem one_card_omega : Fintype.card (Reg.Omega one) = 1 := by decide +kernel

theorem one_C : Reg.C one = Real.sqrt 2 := by
  unfold Reg.C
  show ∏ _i : Fin 1, Real.sqrt (((1 : ℝ) ^ (1 + 1))⁻¹ * ((1 + 1).factorial : ℝ)) = Real.sqrt 2
  rw [Fin.prod_univ_one]
  norm_num [Nat.factorial]

theorem one_state_subsingleton : ∀ s t : Reg.State one, s = t := by decide +kernel

theorem one_PiOm (ω : Reg.Omega one) : Reg.PiOm one ω = 1 := by
  unfold Reg.PiOm
  rw [← diagonal_one]
  congr 1
  funext s
  rw [if_pos]
  intro p _
  exact Subsingleton.elim (α := Fin 1) _ _

theorem one_uom (ω : Reg.Omega one) (t : Reg.State one) :
    Reg.uom one ω t = ((Real.sqrt 2 : ℝ) : ℂ) := by
  unfold Reg.uom
  rw [one_PiOm, Finset.sum_apply, Finset.sum_eq_single t]
  · rw [if_pos (show Reg.pos t = one.root from Subsingleton.elim (α := Fin 1) _ _)]
    simp [one_C]
  · intro b _ hb
    exact absurd (one_state_subsingleton b t) hb
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem one_dot (ω : Reg.Omega one) : star (Reg.uom one ω) ⬝ᵥ Reg.uom one ω = 2 := by
  have h : ∀ t, Reg.uom one ω t = ((Real.sqrt 2 : ℝ) : ℂ) := one_uom ω
  simp only [dotProduct, Pi.star_apply, h]
  rw [Finset.sum_const, Finset.card_univ, one_card_state, one_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem one_moment (c : ℂ) (R : ℕ) :
    Reg.moment one (c • 1) R = 2 * ((Complex.normSq c : ℝ) : ℂ) ^ R := by
  have hA : ∀ ω, Reg.Aom one (c • 1) ω = c • 1 := by
    intro ω
    simp [Reg.Aom, one_PiOm]
  have hP : ∀ ω, (Reg.Aom one (c • 1) ω * (Reg.Aom one (c • 1) ω)ᴴ) ^ R
      = (((Complex.normSq c : ℝ) : ℂ) ^ R) • (1 : Matrix (Reg.State one) (Reg.State one) ℂ) := by
    intro ω
    rw [hA, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, smul_pow,
      one_pow, Complex.star_def, Complex.mul_conj]
  unfold Reg.moment
  simp only [hP, smul_mulVec, one_mulVec, dotProduct_smul, one_dot]
  rw [Finset.sum_const, Finset.card_univ, one_card_omega]
  simp [mul_comm]

theorem one_moment_I : Reg.moment one (Complex.I • 1) 1 = 2 := by
  rw [one_moment]
  simp

theorem one_moment_one : Reg.moment one 1 1 = 2 := by
  have := one_moment 1 1
  rw [one_smul] at this
  rw [this]
  simp

/-! ### `two` -/

theorem two_card_state : Fintype.card (Reg.State two) = 1 := by decide +kernel

theorem two_card_omega : Fintype.card (Reg.Omega two) = 2 := by decide +kernel

theorem two_C : Reg.C two = 1 := by
  simp [Reg.C, two]

theorem two_state_subsingleton : ∀ s t : Reg.State two, s = t := by decide +kernel

theorem two_grp : ∀ s : Reg.State two, ∀ p : two.S, p ∈ Reg.grp s := by decide +kernel

/-- The site `0` and the line `0` of `two`. -/
def z0 : two.S := (0 : Fin 1)
def l0 : two.L z0 := (0 : Fin 2)

/-- The indicator that `Π_ω` keeps the state of `two`. -/
theorem two_PiOm_pos (ω : Reg.Omega two) (h : ω z0 = l0) : Reg.PiOm two ω = 1 := by
  unfold Reg.PiOm
  rw [← diagonal_one]
  congr 1
  funext s
  rw [if_pos]
  intro p _
  have hp : p = z0 := Subsingleton.elim (α := Fin 1) _ _
  rw [hp]
  exact h

theorem two_PiOm_neg (ω : Reg.Omega two) (h : ¬ ω z0 = l0) : Reg.PiOm two ω = 0 := by
  unfold Reg.PiOm
  rw [← diagonal_zero]
  congr 1
  funext s
  rw [if_neg]
  intro hall
  exact h (hall z0 (two_grp s z0))

theorem two_uom_pos (ω : Reg.Omega two) (h : ω z0 = l0) (t : Reg.State two) :
    Reg.uom two ω t = 1 := by
  unfold Reg.uom
  rw [two_PiOm_pos ω h, Finset.sum_apply, Finset.sum_eq_single t]
  · rw [if_pos (show Reg.pos t = two.root from Subsingleton.elim (α := Fin 1) _ _)]
    simp [two_C]
  · intro b _ hb
    exact absurd (two_state_subsingleton b t) hb
  · intro hh
    exact absurd (Finset.mem_univ t) hh

theorem two_uom_neg (ω : Reg.Omega two) (h : ¬ ω z0 = l0) : Reg.uom two ω = 0 := by
  unfold Reg.uom
  rw [two_PiOm_neg ω h]
  simp only [zero_mulVec, smul_zero, ite_self, Finset.sum_const_zero]

theorem two_term (ω : Reg.Omega two) :
    star (Reg.uom two ω) ⬝ᵥ ((Reg.Aom two 1 ω * (Reg.Aom two 1 ω)ᴴ) ^ 1 *ᵥ Reg.uom two ω)
      = if ω z0 = l0 then 1 else 0 := by
  by_cases h : ω z0 = l0
  · rw [if_pos h, pow_one]
    unfold Reg.Aom
    rw [two_PiOm_pos ω h]
    simp only [mul_one, conjTranspose_one, one_mulVec]
    simp only [dotProduct, Pi.star_apply, two_uom_pos ω h]
    rw [Finset.sum_const, Finset.card_univ, two_card_state]
    simp
  · rw [if_neg h, two_uom_neg ω h]
    simp

theorem two_moment : Reg.moment two 1 1 = 1 / 2 := by
  unfold Reg.moment
  simp only [two_term, two_card_omega]
  rw [Finset.sum_boole]
  have hc : (Finset.univ.filter (fun ω : Reg.Omega two => ω z0 = l0)).card = 1 := by
    decide +kernel
  rw [hc]
  norm_num

/-! ### `negV` -/

theorem negV_C : Reg.C negV = 0 := by
  unfold Reg.C
  show ∏ _i : Fin 1, Real.sqrt (((-1 : ℝ) ^ (0 + 1))⁻¹ * ((0 + 1).factorial : ℝ)) = 0
  rw [Fin.prod_univ_one]
  norm_num

theorem negV_moment (AAA : Matrix (Reg.State negV) (Reg.State negV) ℂ) (R : ℕ) :
    Reg.moment negV AAA R = 0 := by
  have hu : ∀ ω, Reg.uom negV ω = 0 := by
    intro ω
    unfold Reg.uom
    simp [negV_C]
  unfold Reg.moment
  simp [hu]

/-! ### `noState` -/

theorem noState_card : Fintype.card (Reg.State noState) = 0 := by decide +kernel

theorem noState_moment (AAA : Matrix (Reg.State noState) (Reg.State noState) ℂ) (R : ℕ) :
    Reg.moment noState AAA R = 0 := by
  have he : IsEmpty (Reg.State noState) := Fintype.card_eq_zero_iff.mp noState_card
  unfold Reg.moment
  simp [dotProduct]

/-! ### The frozen statement -/

theorem pins : Pins :=
  ⟨one_card_state, one_card_omega, one_C, one_moment, one_moment_I, two_card_state,
    two_card_omega, two_C, two_moment, negV_C, negV_moment, noState_card, noState_moment⟩

theorem m1NonVac : M1NonVac := by
  refine ⟨pins, one, 1, 1, le_refl 1, ?_, ?_, ?_, ?_⟩
  · show 1 ≤ 1; exact le_refl 1
  · show 1 ≤ 1; exact le_refl 1
  · intro i; show (0 : ℝ) < 1; norm_num
  · rw [one_moment_one]; norm_num

end MainM1
