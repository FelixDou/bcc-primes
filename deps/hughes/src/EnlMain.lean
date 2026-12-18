import EnlSchur
import EnlPos
import EnlEntry
import CleanPieces

/-!
# module 5 of the proof of `Clean.EnlErr` (n22): assembly.

Weighted Schur test (`isBound_schur_one`) for `M = T^enl - T` at a shared `H`, with weight
`wt s = ∏_{p ∈ G_s \ H} n_p^{-1/2}`. Row sums: `‖M s t‖ wt t / wt s ≤ ∑_{x ∈ G_s \ H} 1[x ∈ G_t] m(G_t) ‖Ψ‖`
(`row_pt`); for each `x` the sum over `t` is reindexed by `(G_t, z_t)` (`reindex`), the position sum is
`psi_row` and the group sum is `group_sum`, giving `C' ν(x)`; then `ν(x) ≤ (v_0 f)⁻¹` and `|G_s \ H| = K`.
Columns are the same with `psi_col`.
-/

namespace Clean.Enl

open Reg Dirty Matrix

variable {X : Data}

open Classical in
/-- Reindex a sum over the states above `H` containing `x` by `(G, z)`. -/
theorem reindex (H : Finset (setup X).S) (x : (setup X).S) (m : Finset (setup X).S → ℝ)
    (hm : ∀ G, 0 ≤ m G) (φ : Finset (setup X).S → Count.Vec → ℝ) (hφ : ∀ G z, 0 ≤ φ G z) (C : ℝ)
    (hC : ∀ G ∈ grpsX H x, ∑ z ∈ X.Zz.points, φ G z ≤ C) :
    ∑ t : Above (setup X) H, (if x ∈ grp t.1 then m (grp t.1) * φ (grp t.1) (pos t.1).1 else 0)
      ≤ C * ∑ G ∈ grpsX H x, m G := by
  rw [← Finset.sum_filter]
  let e : Above (setup X) H → Finset (setup X).S × Count.Vec := fun t => (grp t.1, (pos t.1).1)
  have he : Function.Injective e := by
    intro t1 t2 h
    simp only [e, Prod.mk.injEq] at h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext h.2
    · exact h.1
  calc ∑ t ∈ Finset.univ.filter (fun t : Above (setup X) H => x ∈ grp t.1),
        m (grp t.1) * φ (grp t.1) (pos t.1).1
      = ∑ y ∈ (Finset.univ.filter (fun t : Above (setup X) H => x ∈ grp t.1)).image e,
          m y.1 * φ y.1 y.2 := by
        rw [Finset.sum_image (fun a _ b _ h => he h)]
    _ ≤ ∑ y ∈ grpsX H x ×ˢ X.Zz.points, m y.1 * φ y.1 y.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
          have hx := (Finset.mem_filter.1 ht).2
          refine Finset.mem_product.2 ⟨?_, (pos t.1).2⟩
          simp only [grpsX, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨t.1.2, t.2, hx⟩
        · intro y _ _
          exact mul_nonneg (hm _) (hφ _ _)
    _ = ∑ G ∈ grpsX H x, m G * ∑ z ∈ X.Zz.points, φ G z := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro G _
        rw [Finset.mul_sum]
    _ ≤ ∑ G ∈ grpsX H x, m G * C := by
        apply Finset.sum_le_sum
        intro G hG
        exact mul_le_mul_of_nonneg_left (hC G hG) (hm G)
    _ = C * ∑ G ∈ grpsX H x, m G := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro G _
        ring

/-- If `G_s ∩ G_t ≠ H`, some `x ∈ G_s \ H` lies in `G_t` (the paper's `a_i = b_i`). -/
theorem ind_le (H : Finset (setup X).S) (s t : Above (setup X) H) (h : grp s.1 ∩ grp t.1 ≠ H) :
    (1 : ℝ) ≤ ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then (1 : ℝ) else 0) := by
  have hsub : H ⊆ grp s.1 ∩ grp t.1 := Finset.subset_inter s.2 t.2
  have hss : H ⊂ grp s.1 ∩ grp t.1 := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => h e.symm⟩
  obtain ⟨y, hy, hyH⟩ := Finset.exists_of_ssubset hss
  have hy' : y ∈ grp s.1 \ H := Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hy).1, hyH⟩
  calc (1 : ℝ) = (if y ∈ grp t.1 then (1 : ℝ) else 0) := by
        rw [if_pos (Finset.mem_inter.1 hy).2]
    _ ≤ ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun x => if x ∈ grp t.1 then (1 : ℝ) else 0)
          (fun x _ => by split_ifs <;> norm_num) hy'

/-- `Q ≤ ∑_{x ∈ A} 1[x ∈ B] Q` when the indicator sum is `≥ 1` and `Q ≥ 0`. -/
theorem le_ind_sum (A B : Finset (setup X).S) (Q : ℝ) (hQ : 0 ≤ Q)
    (h : (1 : ℝ) ≤ ∑ x ∈ A, (if x ∈ B then (1 : ℝ) else 0)) :
    Q ≤ ∑ x ∈ A, (if x ∈ B then Q else 0) := by
  have e : ∑ x ∈ A, (if x ∈ B then Q else 0) = (∑ x ∈ A, (if x ∈ B then (1 : ℝ) else 0)) * Q := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring
  rw [e]
  exact le_mul_of_one_le_left hQ h

section Main

variable (k : Kern) (H : Finset (setup X).S)

/-- Row entries. -/
theorem row_pt (hH : IsShared (setup X) H) (hV : ∀ i, 0 < Vb X i) (s t : Above (setup X) H) :
    ‖(Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t‖ *
        (wt H t / wt H s) ≤
      ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ else 0) := by
  have hm : 0 ≤ ∏ p ∈ grp t.1 \ H, nu (setup X) p :=
    Finset.prod_nonneg (fun p _ => (nu_pos hV p).le)
  have hnn : 0 ≤ ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ else 0) :=
    Finset.sum_nonneg (fun x _ => by split_ifs; exact mul_nonneg hm (norm_nonneg _); exact le_rfl)
  rw [M_apply k H hH s t]
  split_ifs with h
  · rw [norm_zero, zero_mul]; exact hnn
  · have hws := wt_pos H s
    have hwt := wt_pos H t
    have hrat : 0 ≤ wt H t / wt H s := div_nonneg hwt.le hws.le
    calc ‖Tenl X k H s t‖ * (wt H t / wt H s)
        ≤ (∏ i : Fin X.K, (Vb X i)⁻¹) * wt H s * wt H t *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ * (wt H t / wt H s) :=
          mul_le_mul_of_nonneg_right (tenl_norm_le k H hV s t) hrat
      _ = ((∏ i : Fin X.K, (Vb X i)⁻¹) * wt H t ^ 2) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ := by
          field_simp
      _ = (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ := by rw [c_wt_sq H hH t]
      _ ≤ _ := le_ind_sum _ _ _ (mul_nonneg hm (norm_nonneg _)) (ind_le H s t h)

/-- Column entries. -/
theorem col_pt (hH : IsShared (setup X) H) (hV : ∀ i, 0 < Vb X i) (s t : Above (setup X) H) :
    ‖(Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t‖ *
        (wt H s / wt H t) ≤
      ∑ x ∈ grp t.1 \ H, (if x ∈ grp s.1 then (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ else 0) := by
  have hm : 0 ≤ ∏ p ∈ grp s.1 \ H, nu (setup X) p :=
    Finset.prod_nonneg (fun p _ => (nu_pos hV p).le)
  have hnn : 0 ≤ ∑ x ∈ grp t.1 \ H, (if x ∈ grp s.1 then (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ else 0) :=
    Finset.sum_nonneg (fun x _ => by split_ifs; exact mul_nonneg hm (norm_nonneg _); exact le_rfl)
  rw [M_apply k H hH s t]
  split_ifs with h
  · rw [norm_zero, zero_mul]; exact hnn
  · have hws := wt_pos H s
    have hwt := wt_pos H t
    have hrat : 0 ≤ wt H s / wt H t := div_nonneg hws.le hwt.le
    have h' : grp t.1 ∩ grp s.1 ≠ H := by rw [Finset.inter_comm]; exact h
    calc ‖Tenl X k H s t‖ * (wt H s / wt H t)
        ≤ (∏ i : Fin X.K, (Vb X i)⁻¹) * wt H s * wt H t *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ * (wt H s / wt H t) :=
          mul_le_mul_of_nonneg_right (tenl_norm_le k H hV s t) hrat
      _ = ((∏ i : Fin X.K, (Vb X i)⁻¹) * wt H s ^ 2) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ := by
          field_simp
      _ = (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ := by rw [c_wt_sq H hH s]
      _ ≤ _ := le_ind_sum _ _ _ (mul_nonneg hm (norm_nonneg _)) (ind_le H t s h')

end Main

/-- `Clean.EnlErr` (n22). -/
theorem enlErr : Clean.EnlErr := by
  intro hT1 X k L A0 f v0 ηm ψm T0 H hB hv0 hV hf hw hη hψ hY hsupp hcmp hH
  have hY0 : 0 < k.Y := by linarith
  have hVpos : ∀ i, 0 < Vb X i := fun i => lt_of_lt_of_le hv0 (hV i)
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hf0 : 0 < f := by linarith
  -- `q = L^{3A_0} ≥ 0` from the comparison bound at `n = 0`
  have hq : 0 ≤ L ^ (3 * A0) := by
    have h0 : 0 ≤ 4 * L ^ (3 * A0) / k.Y := le_trans (norm_nonneg _) (hcmp 0)
    have h1 : 0 ≤ 4 * L ^ (3 * A0) / k.Y * k.Y := mul_nonneg h0 hY0.le
    rw [div_mul_cancel₀ _ hY0.ne'] at h1
    linarith
  set Cc : ℝ := 4 * L ^ (3 * A0) / k.Y with hCc
  set C' : ℝ := ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) with hC'
  set α : ℝ := Cschur X.K v0 ηm ψm T0 * (1 + L ^ (3 * A0)) * f⁻¹ with hαdef
  have hA : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  have hC'le : C' ≤ ηm ^ 2 * ψm * (64 * (2 * |T0| + 1) * (1 + L ^ (3 * A0))) :=
    mul_le_mul_of_nonneg_left (const_le _ _ T0 hq hY) hA
  have hα : 0 ≤ α := by
    simp only [hαdef, Cschur]
    have h1 : 0 ≤ (2 * |T0| + 1) := by positivity
    have h2 : 0 ≤ v0⁻¹ := (inv_pos.2 hv0).le
    have h3 : 0 ≤ 1 + L ^ (3 * A0) := by linarith
    have h4 : 0 ≤ f⁻¹ := (inv_pos.2 hf0).le
    have hK : (0 : ℝ) ≤ (X.K : ℝ) := Nat.cast_nonneg _
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hK) h1) (sq_nonneg ηm)) hψm) h2) h3) h4
    exact this
  -- the final constant
  have hfin : ∀ c : ℝ, c ≤ C' * (v0 * f)⁻¹ → ((setup X).K : ℝ) * c ≤ α := by
    intro c hc
    have hvf : 0 ≤ (v0 * f)⁻¹ := (inv_pos.2 (mul_pos hv0 hf0)).le
    have hK : (0 : ℝ) ≤ ((setup X).K : ℝ) := Nat.cast_nonneg _
    calc ((setup X).K : ℝ) * c
        ≤ ((setup X).K : ℝ) * (ηm ^ 2 * ψm * (64 * (2 * |T0| + 1) * (1 + L ^ (3 * A0))) *
            (v0 * f)⁻¹) :=
          mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hC'le hvf)) hK
      _ = α := by
          simp only [hαdef, Cschur]
          rw [mul_inv]
          change (X.K : ℝ) * _ = _
          ring
  -- the per-site bound: `∑_t 1[x ∈ G_t] m(G_t) ‖Ψ‖ ≤ C' ν(x)`
  have hνx : ∀ x : (setup X).S, x ∉ H → ∀ (m : Finset (setup X).S → ℝ),
      m = (fun G => ∏ p ∈ G \ H, nu (setup X) p) →
      ∀ (φ : Finset (setup X).S → Count.Vec → ℝ), (∀ G z, 0 ≤ φ G z) →
      (∀ G ∈ grpsX H x, ∑ z ∈ X.Zz.points, φ G z ≤ C') →
      ∑ t : Above (setup X) H, (if x ∈ grp t.1 then m (grp t.1) * φ (grp t.1) (pos t.1).1 else 0)
        ≤ C' * nu (setup X) x := by
    intro x hx m hmdef φ hφ hC
    have hm : ∀ G, 0 ≤ m G := by
      intro G; rw [hmdef]; exact Finset.prod_nonneg (fun p _ => (nu_pos hVpos p).le)
    have hC'0 : 0 ≤ C' := by
      have hCc0 : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
      have : 0 ≤ 16 + Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by positivity
      exact mul_nonneg hA this
    refine (reindex H x m hm φ hφ C' hC).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC'0
    rw [hmdef]
    exact group_sum H hH (nu (setup X)) (fun p => (nu_pos hVpos p).le) (band_mass hVpos) x hx
  apply isBound_schur_one _ (wt H) (wt_pos H) α hα
  · -- columns
    intro t
    calc ∑ s, ‖(Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t‖ *
          (wt H s / wt H t)
        ≤ ∑ s : Above (setup X) H, ∑ x ∈ grp t.1 \ H, (if x ∈ grp s.1 then
            (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ else 0) :=
          Finset.sum_le_sum (fun s _ => col_pt k H hH hVpos s t)
      _ = ∑ x ∈ grp t.1 \ H, ∑ s : Above (setup X) H, (if x ∈ grp s.1 then
            (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ else 0) := Finset.sum_comm
      _ ≤ ∑ x ∈ grp t.1 \ H, C' * nu (setup X) x := by
          apply Finset.sum_le_sum
          intro x hx
          exact hνx x (Finset.mem_sdiff.1 hx).2 _ rfl
            (fun G z => ‖Psi k z (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H)) (prodS X (G \ H))‖)
            (fun G z => norm_nonneg _)
            (fun G _ => psi_col k ηm ψm T0 X hT1 hη hψ hY0 hsupp Cc hcmp (pos t.1).1 (pos t.1).2
              _ _ _)
      _ ≤ ((setup X).K : ℝ) * (C' * (v0 * f)⁻¹) := by
          apply sum_le_K _ (band_one hH t.1.2 t.2)
          intro x _
          have hC'0 : 0 ≤ C' := by
            have hCc0 : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
            have : 0 ≤ 16 + Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by positivity
            exact mul_nonneg hA this
          exact mul_le_mul_of_nonneg_left (nu_le hB v0 f hv0 hV hf hw x) hC'0
      _ ≤ α := hfin _ le_rfl
  · -- rows
    intro s
    calc ∑ t, ‖(Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t‖ *
          (wt H t / wt H s)
        ≤ ∑ t : Above (setup X) H, ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then
            (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ else 0) :=
          Finset.sum_le_sum (fun t _ => row_pt k H hH hVpos s t)
      _ = ∑ x ∈ grp s.1 \ H, ∑ t : Above (setup X) H, (if x ∈ grp t.1 then
            (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ else 0) := Finset.sum_comm
      _ ≤ ∑ x ∈ grp s.1 \ H, C' * nu (setup X) x := by
          apply Finset.sum_le_sum
          intro x hx
          exact hνx x (Finset.mem_sdiff.1 hx).2 _ rfl
            (fun G z => ‖Psi k (pos s.1).1 z (prodS X H) (prodS X (G \ H)) (prodS X (grp s.1 \ H))‖)
            (fun G z => norm_nonneg _)
            (fun G _ => psi_row k ηm ψm T0 X hT1 hη hψ hY0 hsupp Cc hcmp (pos s.1).1 (pos s.1).2
              _ _ _)
      _ ≤ ((setup X).K : ℝ) * (C' * (v0 * f)⁻¹) := by
          apply sum_le_K _ (band_one hH s.1.2 s.2)
          intro x _
          have hC'0 : 0 ≤ C' := by
            have hCc0 : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
            have : 0 ≤ 16 + Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by positivity
            exact mul_nonneg hA this
          exact mul_le_mul_of_nonneg_left (nu_le hB v0 f hv0 hV hf hw x) hC'0
      _ ≤ α := hfin _ le_rfl

end Clean.Enl
