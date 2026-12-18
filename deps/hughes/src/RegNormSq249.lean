import RegDefs

/-!
# `normSq (bu D)` in closed form
-/

namespace Reg.Norm249

open Finset

variable (D : Setup)

/-- `C_G^2 = ∏_i ((V_i^(J+1))⁻¹ (J+1)!)` when every `V_i ≥ 0`. -/
noncomputable def csq : ℝ := ∏ i : Fin D.K, ((D.V i ^ (D.J + 1))⁻¹ * ((D.J + 1).factorial : ℝ))

/-- `n_p⁻¹`. -/
noncomputable def rinv (p : D.S) : ℝ := ((n D p : ℕ) : ℝ)⁻¹

theorem C_sq (hV : ∀ i, 0 ≤ D.V i) : C D ^ 2 = csq D := by
  unfold C csq
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  apply Real.sq_sqrt
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (hV i) _)) (Nat.cast_nonneg _)

theorem norm_ov_sq (p : D.S) : ‖ov D p‖ ^ 2 = rinv D p := by
  unfold ov rinv
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Step A: one coordinate of `bu`. -/
theorem norm_bu_sq (hV : ∀ i, 0 ≤ D.V i) (x : RegBasis D) :
    ‖bu D x‖ ^ 2 = if pos x.1.1 = D.root then
      csq D * ((∏ p ∈ grp x.1.1, rinv D p) * ∏ p ∈ (grp x.1.1)ᶜ, rinv D p) else 0 := by
  unfold bu
  split_ifs with h
  · rw [norm_mul, norm_mul, norm_prod, norm_prod, mul_pow, mul_pow, ← prod_pow, ← prod_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, C_sq D hV]
    simp only [norm_ov_sq]
    ring
  · simp

/-- Step B, the free coordinates: summing `∏_{p ∉ G} n_p⁻¹` over the `ω` pinned on `G` gives `1`. -/
theorem sum_pinned (s : State D) :
    ∑ ω : Omega D, (if (∀ p ∈ grp s, ω p = D.line (pos s) p) then ∏ p ∈ (grp s)ᶜ, rinv D p else 0)
      = 1 := by
  let h : (p : D.S) → D.L p → ℝ := fun p l =>
    if p ∈ grp s then (if l = D.line (pos s) p then 1 else 0) else rinv D p
  have hω : ∀ ω : Omega D,
      (if (∀ p ∈ grp s, ω p = D.line (pos s) p) then ∏ p ∈ (grp s)ᶜ, rinv D p else 0) =
        ∏ p, h p (ω p) := by
    intro ω
    rw [← prod_mul_prod_compl (grp s) (fun p => h p (ω p))]
    have e1 : ∏ p ∈ grp s, h p (ω p) =
        ∏ p ∈ grp s, (if ω p = D.line (pos s) p then (1 : ℝ) else 0) := by
      apply prod_congr rfl
      intro p hp
      simp only [h, ite_eq_left hp]
    have e2 : ∏ p ∈ (grp s)ᶜ, h p (ω p) = ∏ p ∈ (grp s)ᶜ, rinv D p := by
      apply prod_congr rfl
      intro p hp
      simp only [h, ite_eq_right (mem_compl.mp hp)]
    rw [e1, e2, prod_boole]
    split_ifs <;> simp
  rw [sum_congr rfl (fun ω _ => hω ω), ← Fintype.prod_sum h]
  apply prod_eq_one
  intro p _
  by_cases hp : p ∈ grp s
  · simp only [h, ite_eq_left hp]
    simp
  · simp only [h, ite_eq_right hp]
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold rinv n
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Steps A and B: `‖bu‖² = ∑_{s, pos s = root} C² ∏_{p ∈ grp s} n_p⁻¹`. -/
theorem normSq_bu_root (hV : ∀ i, 0 ≤ D.V i) :
    normSq (bu D) = ∑ s : State D, if pos s = D.root then csq D * ∏ p ∈ grp s, rinv D p else 0 := by
  unfold normSq
  simp only [norm_bu_sq D hV]
  calc ∑ x : RegBasis D, (if pos x.1.1 = D.root then
          csq D * ((∏ p ∈ grp x.1.1, rinv D p) * ∏ p ∈ (grp x.1.1)ᶜ, rinv D p) else 0)
      = ∑ a ∈ univ.filter (fun a : State D × Omega D => ∀ p ∈ grp a.1, a.2 p = D.line (pos a.1) p),
          (if pos a.1 = D.root then
            csq D * ((∏ p ∈ grp a.1, rinv D p) * ∏ p ∈ (grp a.1)ᶜ, rinv D p) else 0) :=
        Eq.symm (sum_subtype _ (by simp) _)
    _ = ∑ a : State D × Omega D, if (∀ p ∈ grp a.1, a.2 p = D.line (pos a.1) p) then
          (if pos a.1 = D.root then
            csq D * ((∏ p ∈ grp a.1, rinv D p) * ∏ p ∈ (grp a.1)ᶜ, rinv D p) else 0) else 0 :=
        sum_filter _ _
    _ = ∑ s : State D, ∑ ω : Omega D, if (∀ p ∈ grp s, ω p = D.line (pos s) p) then
          (if pos s = D.root then
            csq D * ((∏ p ∈ grp s, rinv D p) * ∏ p ∈ (grp s)ᶜ, rinv D p) else 0) else 0 :=
        Fintype.sum_prod_type _
    _ = ∑ s : State D, if pos s = D.root then csq D * ∏ p ∈ grp s, rinv D p else 0 := by
        apply sum_congr rfl
        intro s _
        by_cases hs : pos s = D.root
        · rw [ite_eq_left hs]
          simp only [ite_eq_left hs]
          have e : ∀ ω : Omega D, (if (∀ p ∈ grp s, ω p = D.line (pos s) p) then
                csq D * ((∏ p ∈ grp s, rinv D p) * ∏ p ∈ (grp s)ᶜ, rinv D p) else 0) =
              (csq D * ∏ p ∈ grp s, rinv D p) *
                (if (∀ p ∈ grp s, ω p = D.line (pos s) p) then ∏ p ∈ (grp s)ᶜ, rinv D p else 0) := by
            intro ω
            split_ifs <;> ring
          rw [sum_congr rfl (fun ω _ => e ω), ← mul_sum, sum_pinned D s, mul_one]
        · rw [ite_eq_right hs]
          simp only [ite_eq_right hs]
          simp

/-- Step C: the states at the root are the `G` with `IsG`. -/
theorem sum_state_root (g : Finset D.S → ℝ) :
    ∑ s : State D, (if pos s = D.root then g (grp s) else 0) = ∑ G ∈ univ.filter (IsG D), g G := by
  calc ∑ s : State D, (if pos s = D.root then g (grp s) else 0)
      = ∑ a ∈ univ.filter (fun a : D.Pos × Finset D.S => IsG D a.2),
          (if a.1 = D.root then g a.2 else 0) :=
        Eq.symm (sum_subtype _ (by simp) _)
    _ = ∑ a : D.Pos × Finset D.S, if IsG D a.2 then (if a.1 = D.root then g a.2 else 0) else 0 :=
        sum_filter _ _
    _ = ∑ z : D.Pos, ∑ G : Finset D.S, if IsG D G then (if z = D.root then g G else 0) else 0 :=
        Fintype.sum_prod_type _
    _ = ∑ G : Finset D.S, ∑ z : D.Pos, if IsG D G then (if z = D.root then g G else 0) else 0 :=
        sum_comm
    _ = ∑ G : Finset D.S, if IsG D G then g G else 0 := by
        apply sum_congr rfl
        intro G _
        by_cases hG : IsG D G
        · simp only [ite_eq_left hG]
          simp
        · simp only [ite_eq_right hG]
          simp
    _ = ∑ G ∈ univ.filter (IsG D), g G := (sum_filter _ _).symm

/-- Step D: `C² ∏_{p ∈ G} n_p⁻¹ = ∏_i ((J+1)! ∏_{p ∈ G_i} ν(p))` for `G` with `IsG`. -/
theorem prod_form (G : Finset D.S) (hG : IsG D G) :
    csq D * ∏ p ∈ G, rinv D p =
      ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p) := by
  have hband : ∀ i : Fin D.K,
      ((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p =
        ((D.V i ^ (D.J + 1))⁻¹ * ((D.J + 1).factorial : ℝ)) *
          ∏ p ∈ G.filter (fun p => D.band p = i), rinv D p := by
    intro i
    have e : ∏ p ∈ G.filter (fun p => D.band p = i), nu D p =
        ∏ p ∈ G.filter (fun p => D.band p = i), ((D.V i)⁻¹ * rinv D p) := by
      apply prod_congr rfl
      intro p hp
      have hb : D.band p = i := (mem_filter.mp hp).2
      unfold nu rinv
      rw [hb, mul_inv]
    rw [e, prod_mul_distrib, prod_const, hG i, inv_pow]
    ring
  rw [prod_congr rfl (fun i _ => hband i), prod_mul_distrib, prod_fiberwise G D.band (rinv D)]
  rfl

/-- The equality of `Reg.VacuumNorm` (line 703). -/
theorem normSq_bu_eq (hV : ∀ i, 0 ≤ D.V i) :
    normSq (bu D) = ∑ G ∈ univ.filter (IsG D),
        ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p) := by
  rw [normSq_bu_root D hV]
  refine (sum_state_root D (fun G => csq D * ∏ p ∈ G, rinv D p)).trans ?_
  apply sum_congr rfl
  intro G hG
  exact prod_form D G (mem_filter.mp hG).2

end Reg.Norm249
