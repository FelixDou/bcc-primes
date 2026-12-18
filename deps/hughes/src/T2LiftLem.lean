import DirtyT2

/-!
Helper lemmas for the frozen T2 pieces `Dirty.SummandsF` (n9), `Dirty.SummandsBk` (n10), `Dirty.DetS` (n11)
and `Dirty.DetT` (n12) of `DirtyT2.lean`. Nothing frozen is restated; every definition used is the frozen one.

* `lift_of_ne` : a nonzero entry of `Reg.MSI` satisfies `Dirty.LiftCond` (every factor of the entry is
 nonzero, and each factor is an indicator of one clause of `LiftCond`).
* `msi_zero_of_not` : the entry of `MSI (AAAof good κ)` vanishes off joined good pairs.
* `msi_norm` : on a joined good pair with `LiftCond` and `V ≥ 0`,
 `‖MSI (AAAof good κ) q q'‖ = c ‖κ‖ a b`, `c = ∏_i (V_i (J+1))⁻¹`, `a = ∏ n_p^{-1/2}` over the sites of
 `G \ G'` with band outside `I`, `b` the same over `G' \ G` with band outside `St`.
* `gw_cross` : under `LiftCond`, `g(q) b = g(q') a` (the sets `(G ∪ E) ⊔ Y` and `(G' ∪ E') ⊔ X` agree).
* `band_prod` : if `G \ H` meets every band in exactly one site, `c a² = (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏ ν(p)`.
-/

namespace Dirty
namespace P263

open Reg

variable {D : Setup}

/-- A nonzero entry of `MSI` satisfies the lift conditions. -/
theorem lift_of_ne {AAA : Matrix (State D) (State D) ℂ} {St I : Finset (Fin D.K)} {q q' : Quad D}
    (h : MSI D AAA St I q q' ≠ 0) : LiftCond D St I q q' := by
  have h3 := right_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  rw [Finset.prod_ne_zero_iff] at h1 h2 h3
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hx := h1 p (Finset.mem_compl.mpr hp)
    by_contra hc
    exact hx (ite_eq_right hc)
  · have hx := h2 p hp
    by_cases hb : D.band p ∈ I
    · rw [ite_eq_left hb] at hx ⊢
      by_contra hc
      exact hx (ite_eq_right hc)
    · rw [ite_eq_right hb] at hx ⊢
      by_contra hc
      exact hx (ite_eq_right hc)
  · have hx := h3 p hp
    by_cases hb : D.band p ∈ St
    · rw [ite_eq_left hb] at hx ⊢
      by_contra hc
      exact hx (ite_eq_right hc)
    · rw [ite_eq_right hb] at hx ⊢
      by_contra hc
      exact hx (ite_eq_right hc)

/-- Off the lift conditions the entry of `MSI` is zero. -/
theorem msi_zero_of_not_lift {AAA : Matrix (State D) (State D) ℂ} {St I : Finset (Fin D.K)}
    {q q' : Quad D} (h : ¬ LiftCond D St I q q') : MSI D AAA St I q q' = 0 := by
  by_contra h0
  exact h (lift_of_ne h0)

/-- Two finsets with the same differences against a third are equal. -/
theorem finset_eq_of_sdiff {α : Type} [DecidableEq α] {A B H : Finset α}
    (h1 : H \ A = H \ B) (h2 : A \ H = B \ H) : A = B := by
  ext p
  constructor
  · intro hA
    by_cases hp : p ∈ H
    · by_contra hB
      have hm : p ∈ H \ B := Finset.mem_sdiff.mpr ⟨hp, hB⟩
      rw [← h1] at hm
      exact (Finset.mem_sdiff.mp hm).2 hA
    · have hm : p ∈ A \ H := Finset.mem_sdiff.mpr ⟨hA, hp⟩
      rw [h2] at hm
      exact (Finset.mem_sdiff.mp hm).1
  · intro hB
    by_cases hp : p ∈ H
    · by_contra hA
      have hm : p ∈ H \ A := Finset.mem_sdiff.mpr ⟨hp, hA⟩
      rw [h1] at hm
      exact (Finset.mem_sdiff.mp hm).2 hB
    · have hm : p ∈ B \ H := Finset.mem_sdiff.mpr ⟨hB, hp⟩
      rw [← h2] at hm
      exact (Finset.mem_sdiff.mp hm).1

/-- Quadruples are equal when their states and their `Option` functions agree. -/
theorem quad_ext {q₁ q₂ : Quad D} (hz : pos q₁.1.1 = pos q₂.1.1) (hG : grp q₁.1.1 = grp q₂.1.1)
    (hf : ∀ p, q₁.1.2 p = q₂.1.2 p) : q₁ = q₂ :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hz hG)) (funext hf))

open Classical in
/-- Off joined good pairs the entry of `MSI (AAAof good κ)` is zero. -/
theorem msi_zero_of_not (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (q q' : Quad D)
    (hA : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1)) :
    MSI D (AAAof D good κ) St I q q' = 0 := by
  have h0 : AAAof D good κ q.1.1 q'.1.1 = 0 := by
    simp only [AAAof]
    exact ite_eq_right hA
  simp only [MSI]
  rw [h0, zero_mul, zero_mul, zero_mul]

/-- The weight `g` is positive. -/
theorem gw_pos (q : Quad D) : 0 < gw D q := by
  unfold gw
  apply Finset.prod_pos
  intro p _
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- `‖n_p^{-1/2}‖ = n_p^{-1/2}` for the complex `ov`. -/
theorem norm_ov (p : D.S) : ‖ov D p‖ = (Real.sqrt (n D p : ℝ))⁻¹ := by
  unfold ov
  exact Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))

open Classical in
/-- The norm of an entry of `MSI (AAAof good κ)` on a joined good pair under the lift conditions. -/
theorem msi_norm (good : State D → Prop) (κ : State D → State D → ℂ) (hV : ∀ i, 0 ≤ D.V i)
    (St I : Finset (Fin D.K)) (q q' : Quad D)
    (hA : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1) (hL : LiftCond D St I q q') :
    ‖MSI D (AAAof D good κ) St I q q'‖ =
      (∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) * ‖κ q.1.1 q'.1.1‖ *
      (∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) *
      (∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St), (Real.sqrt (n D p : ℝ))⁻¹) := by
  have hc : 0 ≤ ∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (mul_nonneg (hV i) (by positivity)))
  have hAAA : AAAof D good κ q.1.1 q'.1.1 =
      ((∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹ : ℝ) : ℂ) * κ q.1.1 q'.1.1 := by
    simp only [AAAof]
    exact ite_eq_left hA
  have e1 : ‖∏ p ∈ (grp q.1.1 ∪ grp q'.1.1)ᶜ, (if q.1.2 p = q'.1.2 p then (1 : ℂ) else 0)‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro p hp
    rw [ite_eq_left (hL.1 p (Finset.mem_compl.mp hp)), norm_one]
  have e2 : ‖∏ p ∈ grp q.1.1 \ grp q'.1.1,
      (if D.band p ∈ I then (if q'.1.2 p = some (D.line (pos q.1.1) p) then (1 : ℂ) else 0)
        else (if q'.1.2 p = none then ov D p else 0))‖ =
      ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹ := by
    rw [norm_prod, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    have hl := hL.2.1 p hp
    by_cases hb : D.band p ∈ I
    · rw [ite_eq_left hb] at hl
      rw [ite_eq_left hb, ite_eq_left hl, ite_eq_right (not_not.mpr hb), norm_one]
    · rw [ite_eq_right hb] at hl
      rw [ite_eq_right hb, ite_eq_left hl, ite_eq_left hb, norm_ov]
  have e3 : ‖∏ p ∈ grp q'.1.1 \ grp q.1.1,
      (if D.band p ∈ St then (if q.1.2 p = some (D.line (pos q'.1.1) p) then (1 : ℂ) else 0)
        else (if q.1.2 p = none then ov D p else 0))‖ =
      ∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St), (Real.sqrt (n D p : ℝ))⁻¹ := by
    rw [norm_prod, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    have hl := hL.2.2 p hp
    by_cases hb : D.band p ∈ St
    · rw [ite_eq_left hb] at hl
      rw [ite_eq_left hb, ite_eq_left hl, ite_eq_right (not_not.mpr hb), norm_one]
    · rw [ite_eq_right hb] at hl
      rw [ite_eq_right hb, ite_eq_left hl, ite_eq_left hb, norm_ov]
  simp only [MSI]
  rw [norm_mul, norm_mul, norm_mul, e1, e2, e3, hAAA, norm_mul, Complex.norm_of_nonneg hc]
  ring

/-- Under the lift conditions, `g(q) · b = g(q') · a`. -/
theorem gw_cross (St I : Finset (Fin D.K)) (q q' : Quad D) (hL : LiftCond D St I q q') :
    gw D q * ∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St), (Real.sqrt (n D p : ℝ))⁻¹ =
    gw D q' * ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := hL
  have hd1 : Disjoint (grp q.1.1 ∪ exc q)
      ((grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St)) := by
    rw [Finset.disjoint_left]
    intro p hp hpY
    rw [Finset.mem_filter, Finset.mem_sdiff] at hpY
    obtain ⟨⟨hG', hG⟩, hb⟩ := hpY
    have hf := h3 p (Finset.mem_sdiff.mpr ⟨hG', hG⟩)
    rw [ite_eq_right hb] at hf
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact hG hp
    · simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hf] at hp
      simp at hp
  have hd2 : Disjoint (grp q'.1.1 ∪ exc q')
      ((grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I)) := by
    rw [Finset.disjoint_left]
    intro p hp hpX
    rw [Finset.mem_filter, Finset.mem_sdiff] at hpX
    obtain ⟨⟨hG, hG'⟩, hb⟩ := hpX
    have hf := h2 p (Finset.mem_sdiff.mpr ⟨hG, hG'⟩)
    rw [ite_eq_right hb] at hf
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact hG' hp
    · simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hf] at hp
      simp at hp
  have hU : (grp q.1.1 ∪ exc q) ∪ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St) =
      (grp q'.1.1 ∪ exc q') ∪ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, exc, Finset.mem_univ, true_and]
    by_cases hG : p ∈ grp q.1.1
    · by_cases hG' : p ∈ grp q'.1.1
      · simp [hG, hG']
      · have hf := h2 p (Finset.mem_sdiff.mpr ⟨hG, hG'⟩)
        by_cases hb : D.band p ∈ I
        · rw [ite_eq_left hb] at hf
          simp [hG, hG', hb, hf]
        · rw [ite_eq_right hb] at hf
          simp [hG, hG', hb, hf]
    · by_cases hG' : p ∈ grp q'.1.1
      · have hf := h3 p (Finset.mem_sdiff.mpr ⟨hG', hG⟩)
        by_cases hb : D.band p ∈ St
        · rw [ite_eq_left hb] at hf
          simp [hG, hG', hb, hf]
        · rw [ite_eq_right hb] at hf
          simp [hG, hG', hb, hf]
      · have hf := h1 p (by simp [hG, hG'])
        simp [hG, hG', hf]
  unfold gw
  rw [← Finset.prod_union hd1, ← Finset.prod_union hd2, hU]

/-- If `G` meets band `i` in `J+1` sites and `G ∩ H` in `J`, then `G \ H` meets it in one. -/
theorem band_card (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (i : Fin D.K) :
    ((G \ H).filter (fun p => D.band p = i)).card = 1 := by
  have hsub : (G ∩ H).filter (fun p => D.band p = i) ⊆ G.filter (fun p => D.band p = i) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : (G \ H).filter (fun p => D.band p = i) =
      G.filter (fun p => D.band p = i) \ (G ∩ H).filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, hG i, hJ i]
  omega

/-- `band` maps the sites of `G \ H` with band outside `I` bijectively onto the complement of `I`. -/
theorem prod_compl_band (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (I : Finset (Fin D.K)) :
    ∏ i ∈ Iᶜ, (D.V i)⁻¹ = ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (D.V (D.band p))⁻¹ := by
  symm
  apply Finset.prod_bij (fun p _ => D.band p)
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_compl.mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ he
    rw [Finset.mem_filter] at hp₁ hp₂
    have h1 := band_card G H hG hJ (D.band p₁)
    have m1 : p₁ ∈ (G \ H).filter (fun p => D.band p = D.band p₁) :=
      Finset.mem_filter.mpr ⟨hp₁.1, rfl⟩
    have m2 : p₂ ∈ (G \ H).filter (fun p => D.band p = D.band p₁) :=
      Finset.mem_filter.mpr ⟨hp₂.1, he.symm⟩
    exact Finset.card_le_one.mp (le_of_eq h1) p₁ m1 p₂ m2
  · intro i hi
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (band_card G H hG hJ i)
    have hm : p ∈ (G \ H).filter (fun p => D.band p = i) := by
      rw [hp]
      exact Finset.mem_singleton_self p
    rw [Finset.mem_filter] at hm
    refine ⟨p, ?_, hm.2⟩
    rw [Finset.mem_filter]
    refine ⟨hm.1, ?_⟩
    rw [hm.2]
    exact Finset.mem_compl.mp hi
  · intro p _
    rfl

/-- The band computation: `c a² = (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏ ν(p)` over the sites of `G \ H` outside `I`. -/
theorem band_prod (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (I : Finset (Fin D.K)) :
    (∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) *
      (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) *
      (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) =
    (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ I, (D.V i)⁻¹) *
      ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), nu D p := by
  have hc : (∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) =
      (∏ i : Fin D.K, (D.V i)⁻¹) * (((D.J : ℝ) + 1) ^ D.K)⁻¹ := by
    simp_rw [mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hsplit : ∏ i : Fin D.K, (D.V i)⁻¹ = (∏ i ∈ I, (D.V i)⁻¹) * ∏ i ∈ Iᶜ, (D.V i)⁻¹ :=
    (Finset.prod_mul_prod_compl I _).symm
  have hsq : (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) *
      (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) =
      ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), ((n D p : ℝ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hnu : ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), nu D p =
      (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (D.V (D.band p))⁻¹) *
        ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), ((n D p : ℝ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [nu, mul_inv]
  rw [mul_assoc, hsq, hnu, hc, hsplit, prod_compl_band G H hG hJ I]
  ring

end P263
end Dirty
