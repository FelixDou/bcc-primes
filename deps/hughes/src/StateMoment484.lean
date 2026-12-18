import ProjectedPaths484

namespace ModelPath484
open Classical Reg Count Dirty Engine Matrix RootDecomp479

variable (D : Setup)

noncomputable def statePaths (R : ℕ) (x : State D) : Finset (Fin (2*R+1) → State D) :=
  Finset.univ.filter (fun p => p 0 = x ∧ p (Fin.last (2*R)) = x)

lemma projected_paths (hAlt : AltPath) (M : Matrix (State D) (State D) ℂ)
    (ω : Omega D) (R : ℕ) (hR : 1 ≤ R) (x : State D) :
    ((Aom D M ω * (Aom D M ω)ᴴ)^R) x x =
    ∑ p ∈ statePaths D R x,
      if pinned D (fun j => grp (p j)) (fun j => pos (p j)) ω then
        altWt M (2*R) p else 0 := by
  rw [hAlt]
  unfold statePaths
  apply Finset.sum_congr rfl
  intro p hp
  change altWt (Aom D M ω) (2*R) p = _
  rw [Aom_gate, altWt_gate M (pin D ω) (2*R) (by omega)]
  exact ite_congr (by rfl) (fun _ => rfl) (fun _ => rfl)

lemma projected_zero (hAlt : AltPath) (M : Matrix (State D) (State D) ℂ)
    (ω : Omega D) (R : ℕ) (hR : 1 ≤ R) (x : State D) (hx : ¬ pin D ω x) :
    ((Aom D M ω * (Aom D M ω)ᴴ)^R) x x = 0 := by
  rw [projected_paths D hAlt M ω R hR x]
  apply Finset.sum_eq_zero
  intro p hp
  have hp0 := (Finset.mem_filter.mp hp).2.1
  have hpin : ¬ pinned D (fun j => grp (p j)) (fun j => pos (p j)) ω := by
    intro h
    apply hx
    simpa [pin, hp0] using h 0
  simp [hpin]

lemma start_quadratic (hAlt : AltPath) (M : Matrix (State D) (State D) ℂ)
    (ω : Omega D) (R : ℕ) (hR : 1 ≤ R) (x : State D) (hx : pos x = D.root) :
    star (uomG D ω (grp x)) ⬝ᵥ
      (((Aom D M ω * (Aom D M ω)ᴴ)^R) *ᵥ uomG D ω (grp x)) =
      ((C D ^ 2 : ℝ) : ℂ) * ((Aom D M ω * (Aom D M ω)ᴴ)^R) x x := by
  rw [uomG_root D ω x hx, quad_single]
  by_cases hp : pin D ω x
  · simp [hp, pow_two, mul_comm, mul_left_comm, mul_assoc]
  · simp [hp, projected_zero D hAlt M ω R hR x hp]

lemma moment_state_paths (hAlt : AltPath) (M : Matrix (State D) (State D) ℂ)
    (R : ℕ) (hR : 1 ≤ R) (x : State D) (hx : pos x = D.root) :
    momentG D M R (grp x) = ((C D ^ 2 : ℝ) : ℂ) *
      ∑ p ∈ statePaths D R x,
        if coherent D (fun j => grp (p j)) (fun j => pos (p j)) then
          altWt M (2*R) p * ∏ q ∈ used D (fun j => grp (p j)), (n D q : ℂ)⁻¹ else 0 := by
  unfold momentG
  simp_rw [start_quadratic D hAlt M _ R hR x hx]
  rw [← Finset.mul_sum, mul_left_comm]
  congr 1
  simp_rw [projected_paths D hAlt M _ R hR x]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have he (ω : Omega D) :
      (if pinned D (fun j => grp (p j)) (fun j => pos (p j)) ω then
        altWt M (2*R) p else 0) =
      altWt M (2*R) p *
        ind (pinned D (fun j => grp (p j)) (fun j => pos (p j)) ω) := by
    unfold ind
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.mul_sum, mul_left_comm, line_average]
  unfold ind
  split_ifs <;> simp [mul_assoc]

end ModelPath484
