import EnlComb

/-!
# module 4 of the proof of `Clean.EnlErr` (n22): entries of `T^enl - T`.

On the paper's instance `Dirty.setup X`, at a shared `H`:
* `n_eq`, `nu_eq`: `n_p = p + 1`, `ν(p) = (V_i (p+1))⁻¹` (Dirty R271Gen);
* `nu_le`: `ν(p) ≤ (v_0 f)⁻¹` (BandHyp: `p > e^{w_i} ≥ f`; `V_i ≥ v_0`);
* `band_mass`: `∑_{band p = i} ν(p) ≤ 1` (`∑_{p ∈ P_i} 1/(p+1) ≤ V_i`);
* `tenl_eq_th`: `T^enl = T` on the pairs with `G ∩ G' = H` (pin (d) of `CleanDefs.DefsPins`), so
 `M_apply`: `(T^enl - T)(s,t) = 0` if `G ∩ G' = H` and `= T^enl(s,t)` otherwise;
* `tenl_norm_le`: `‖T^enl(s,t)‖ ≤ ∏_i V_i⁻¹ · wt s · wt t · ‖Ψ‖`, `wt s = ∏_{p ∈ G_s \ H} n_p^{-1/2}`;
* `c_wt_sq`: `∏_i V_i⁻¹ · wt t² = ∏_{p ∈ G_t \ H} ν(p)` (the weight `m(a)` of line 771).
-/

namespace Clean.Enl

open Reg Dirty

variable {X : Data}

/-- The prime of a site. -/
noncomputable def vS (q : (setup X).S) : ℕ := val (X := X) q

theorem site_ext {q1 q2 : (setup X).S} (h1 : (setup X).band q1 = (setup X).band q2)
    (h2 : vS q1 = vS q2) : q1 = q2 := by
  obtain ⟨i1, p1, hp1⟩ := q1
  obtain ⟨i2, p2, hp2⟩ := q2
  change i1 = i2 at h1
  change p1 = p2 at h2
  subst h1
  subst h2
  rfl

theorem vS_mem {q : (setup X).S} {i : Fin (setup X).K} (h : (setup X).band q = i) :
    vS q ∈ P X i := by
  obtain ⟨i1, p1, hp1⟩ := q
  change i1 = i at h
  subst h
  exact hp1

theorem vS_prime (q : (setup X).S) : (vS q).Prime := (Finset.mem_filter.1 q.2.2).2

theorem vS_gt (hB : BandHyp X) (q : (setup X).S) : Real.exp (X.w ((setup X).band q)) < vS q :=
  (hB.1 q.1 q.2.1 (Finset.mem_filter.1 q.2.2).1).2

/-- `n_p = p + 1` at every site. -/
theorem n_eq (q : (setup X).S) : n (setup X) q = vS q + 1 := by
  have : NeZero q.2.1 := ⟨(Finset.mem_filter.1 q.2.2).2.ne_zero⟩
  unfold n
  rw [show Fintype.card ((setup X).L q) = Fintype.card (Option (ZMod q.2.1)) from
    Fintype.card_congr (Equiv.refl _), Fintype.card_option, ZMod.card]
  rfl

/-- `ν(q) = (V_i (p+1))⁻¹`. -/
theorem nu_eq (q : (setup X).S) :
    nu (setup X) q = (Vb X ((setup X).band q) * ((vS q : ℝ) + 1))⁻¹ := by
  unfold nu
  rw [n_eq]
  push_cast
  rfl

theorem nu_pos (hV : ∀ i, 0 < Vb X i) (q : (setup X).S) : 0 < nu (setup X) q := by
  rw [nu_eq]
  exact inv_pos.2 (mul_pos (hV _) (by positivity))

/-- `ν(q) ≤ (v_0 f)⁻¹` (line 771: `p > e^{w_i} ≥ f`). -/
theorem nu_le (hB : BandHyp X) (v0 f : ℝ) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (q : (setup X).S) : nu (setup X) q ≤ (v0 * f)⁻¹ := by
  rw [nu_eq]
  have hf0 : 0 < f := by linarith
  have h1 : f ≤ (vS q : ℝ) + 1 := by
    have e1 : f = Real.exp (Real.log f) := (Real.exp_log hf0).symm
    have e2 : Real.exp (Real.log f) ≤ Real.exp (X.w ((setup X).band q)) :=
      Real.exp_le_exp.2 (hw _)
    have e3 := vS_gt hB q
    linarith
  apply inv_anti₀ (mul_pos hv0 hf0)
  exact mul_le_mul (hV _) h1 hf0.le (le_trans hv0.le (hV _))

open Classical in
/-- Every band has `ν`-mass at most `1` (line 771: `∑_p ν_i(p) ≤ 1`). -/
theorem band_mass (hV : ∀ i, 0 < Vb X i) (i : Fin (setup X).K) :
    ∑ p ∈ Finset.univ.filter (fun p => (setup X).band p = i), nu (setup X) p ≤ 1 := by
  let F := Finset.univ.filter (fun p : (setup X).S => (setup X).band p = i)
  let g : ℕ → ℝ := fun p => (Vb X i * ((p : ℝ) + 1))⁻¹
  have hg0 : ∀ p, 0 ≤ g p := fun p => inv_nonneg.2 (mul_nonneg (hV i).le (by positivity))
  have h1 : ∑ p ∈ F, nu (setup X) p = ∑ p ∈ F, g (vS p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [nu_eq, (Finset.mem_filter.1 hp).2]
  have h2 : ∑ p ∈ F, g (vS p) = ∑ p ∈ F.image vS, g p := by
    rw [Finset.sum_image]
    intro p hp q hq h
    exact site_ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) h
  have h3 : ∑ p ∈ F.image vS, g p ≤ ∑ p ∈ P X i, g p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact vS_mem (Finset.mem_filter.1 hq).2
    · intro p _ _; exact hg0 p
  have h4 : ∑ p ∈ P X i, g p ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (0 : ℝ) < p := by
      have := (Finset.mem_filter.1 hp).2.pos
      exact_mod_cast this
    simp only [g]
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (mul_pos (hV i) hp2) (mul_le_mul_of_nonneg_left (by linarith) (hV i).le)
  have h5 : ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) = 1 := by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (hV i).ne'
  calc ∑ p ∈ Finset.univ.filter (fun p => (setup X).band p = i), nu (setup X) p
      = ∑ p ∈ F, nu (setup X) p := rfl
    _ ≤ 1 := by rw [h1, h2]; exact (h3.trans h4).trans h5.le

/-- The Schur weight `wt s = ∏_{p ∈ G_s \ H} n_p^{-1/2}`. -/
noncomputable def wt (H : Finset (setup X).S) (s : Above (setup X) H) : ℝ :=
  ∏ p ∈ grp s.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹

theorem n_pos (p : (setup X).S) : (0 : ℝ) < (n (setup X) p : ℝ) := by
  rw [n_eq]; positivity

theorem wt_pos (H : Finset (setup X).S) (s : Above (setup X) H) : 0 < wt H s :=
  Finset.prod_pos (fun p _ => inv_pos.2 (Real.sqrt_pos.2 (n_pos p)))

theorem norm_prod_ov (A : Finset (setup X).S) :
    ‖∏ p ∈ A, ov (setup X) p‖ = ∏ p ∈ A, (Real.sqrt (n (setup X) p : ℝ))⁻¹ := by
  rw [norm_prod]
  apply Finset.prod_congr rfl
  intro p _
  unfold ov
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]

/-- The scalar of (eq:A) times `(J+1)^K` is `∏_i V_i⁻¹`. -/
theorem scalar_eq :
    ((X.J : ℂ) + 1) ^ X.K * ((∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹ : ℝ) : ℂ) =
      ((∏ i : Fin X.K, (Vb X i)⁻¹ : ℝ) : ℂ) := by
  have hJ : ((X.J : ℝ) + 1) ≠ 0 := by positivity
  have hr : ((X.J : ℝ) + 1) ^ X.K * ∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹ =
      ∏ i : Fin X.K, (Vb X i)⁻¹ := by
    rw [Finset.prod_congr rfl (fun i _ => mul_inv (Vb X i) ((X.J : ℝ) + 1)),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hJ), mul_one]
  have hc : ((X.J : ℂ) + 1) ^ X.K = ((((X.J : ℝ) + 1) ^ X.K : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, ← Complex.ofReal_mul, hr]

/-- Pin (d): `T^enl = T` on the pairs with `G ∩ G' = H`. -/
theorem tenl_eq_th (k : Kern) (H : Finset (setup X).S) (hH : IsShared (setup X) H)
    (s t : Above (setup X) H) (h : grp s.1 ∩ grp t.1 = H) :
    Tenl X k H s t = TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H s t := by
  have hJ : Joined (setup X) s.1 t.1 := by
    intro i; rw [h]; exact hH i
  have hst : grp s.1 \ grp t.1 = grp s.1 \ H := by
    rw [← Finset.sdiff_inter_self_left, h]
  have hts : grp t.1 \ grp s.1 = grp t.1 \ H := by
    rw [← Finset.sdiff_inter_self_left, Finset.inter_comm, h]
  have hD : Dprod X s.1 t.1 = prodS X H := by unfold Dprod prodS; rw [h]
  have ha : aprod X s.1 t.1 = prodS X (grp t.1 \ H) := by unfold aprod prodS; rw [hts]
  have hb : bprod X s.1 t.1 = prodS X (grp s.1 \ H) := by unfold bprod prodS; rw [hst]
  unfold TH Nmat AAAof Tenl kPsi
  rw [if_pos h, hst, hts, hD, ha, hb]
  have e : (((setup X).J : ℂ) + 1) ^ (setup X).K *
      ((∏ i, ((setup X).V i * (((setup X).J : ℝ) + 1))⁻¹ : ℝ) : ℂ) =
      ((∏ i : Fin X.K, (Vb X i)⁻¹ : ℝ) : ℂ) := scalar_eq
  by_cases hg : Good X k s.1 ∧ Good X k t.1
  · rw [if_pos hg, if_pos (show Joined (setup X) s.1 t.1 ∧ Good X k s.1 ∧ Good X k t.1 from
      ⟨hJ, hg⟩), ← e]
    ring
  · rw [if_neg hg, if_neg (show ¬ (Joined (setup X) s.1 t.1 ∧ Good X k s.1 ∧ Good X k t.1) from
      fun h' => hg h'.2)]
    ring

/-- The entries of `T^enl - T`. -/
theorem M_apply (k : Kern) (H : Finset (setup X).S) (hH : IsShared (setup X) H)
    (s t : Above (setup X) H) :
    (Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t =
      if grp s.1 ∩ grp t.1 = H then 0 else Tenl X k H s t := by
  rw [Matrix.sub_apply]
  by_cases h : grp s.1 ∩ grp t.1 = H
  · rw [if_pos h, tenl_eq_th k H hH s t h, sub_self]
  · rw [if_neg h]
    unfold TH
    rw [if_neg h, sub_zero]

/-- `‖T^enl(s,t)‖ ≤ ∏_i V_i⁻¹ · wt s · wt t · ‖Ψ‖`. -/
theorem tenl_norm_le (k : Kern) (H : Finset (setup X).S) (hV : ∀ i, 0 < Vb X i)
    (s t : Above (setup X) H) :
    ‖Tenl X k H s t‖ ≤ (∏ i : Fin X.K, (Vb X i)⁻¹) * wt H s * wt H t *
      ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
        (prodS X (grp s.1 \ H))‖ := by
  classical
  have hc : 0 ≤ ∏ i : Fin X.K, (Vb X i)⁻¹ := Finset.prod_nonneg (fun i _ => (inv_pos.2 (hV i)).le)
  unfold Tenl
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
    norm_prod_ov, norm_prod_ov]
  have hind : ‖(if Good X k s.1 ∧ Good X k t.1 then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have hw1 := (wt_pos H s).le
  have hw2 := (wt_pos H t).le
  unfold wt at hw1 hw2 ⊢
  calc ‖(if Good X k s.1 ∧ Good X k t.1 then (1 : ℂ) else 0)‖ * (∏ i : Fin X.K, (Vb X i)⁻¹) *
        (∏ p ∈ grp s.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹) *
        (∏ p ∈ grp t.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖
      ≤ 1 * (∏ i : Fin X.K, (Vb X i)⁻¹) *
        (∏ p ∈ grp s.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹) *
        (∏ p ∈ grp t.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ := by gcongr
    _ = _ := by ring

/-- `∏_i V_i⁻¹ · wt t² = ∏_{p ∈ G_t \ H} ν(p)`. -/
theorem c_wt_sq (H : Finset (setup X).S) (hH : IsShared (setup X) H) (t : Above (setup X) H) :
    (∏ i : Fin X.K, (Vb X i)⁻¹) * wt H t ^ 2 = ∏ p ∈ grp t.1 \ H, nu (setup X) p := by
  have hband := band_one hH t.1.2 t.2
  have h1 : ∏ i : Fin X.K, (Vb X i)⁻¹ = ∏ p ∈ grp t.1 \ H, (Vb X ((setup X).band p))⁻¹ :=
    (prod_band (grp t.1 \ H) hband (fun i => (Vb X i)⁻¹)).symm
  have h2 : wt H t ^ 2 = ∏ p ∈ grp t.1 \ H, ((n (setup X) p : ℝ))⁻¹ := by
    unfold wt
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    rw [inv_pow, Real.sq_sqrt (n_pos p).le]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  unfold nu
  rw [mul_inv]
  rfl

end Clean.Enl
