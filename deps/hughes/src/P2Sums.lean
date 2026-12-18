import P2Count

namespace P2
open Reg Clean Matrix

noncomputable def incidenceEquiv (D : Setup) :
    (Σ H : Shared D, Above D H.1) ≃ (Σ s : State D, Inc D s) where
  toFun a := ⟨a.2.1, ⟨a.1, a.2.2⟩⟩
  invFun a := ⟨a.2.1, ⟨a.1, a.2.2⟩⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

theorem sum_incidence (D : Setup) {R : Type} [AddCommMonoid R]
    (f : ∀ H : Shared D, Above D H.1 → R) :
    (∑ H : Shared D, ∑ s : Above D H.1, f H s) =
      ∑ s : State D, ∑ H : Inc D s, f H.1 ⟨s, H.2⟩ := by
  classical
  have h := Fintype.sum_equiv (incidenceEquiv D)
    (fun a => f a.1 a.2) (fun a => f a.2.1 ⟨a.1, a.2.2⟩) (fun _ => rfl)
  simpa only [Fintype.sum_sigma] using h

theorem restriction_energy (D : Setup) (x : State D → ℂ) :
    (∑ H : Shared D, normSq (fun s : Above D H.1 => x s.1)) ≤
      ((D.J + 1 : ℕ) ^ D.K : ℝ) * normSq x := by
  classical
  simp only [normSq]
  rw [sum_incidence, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast card_inc_le D s

theorem norm_sum_sq {I : Type} [Fintype I] (z : I → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  calc
    ‖∑ i, z i‖ ^ 2 ≤ (∑ i, ‖z i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖z i‖))

end P2
