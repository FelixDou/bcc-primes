import R271Gen

/-! The data of a row `s` of a column `t` (the paper lines 661, 800-801):
the tuples `T_f` (`xT`, the `b_i` with `i ∉ I`) and `Z` (`yT`, the `b_i` with `i ∈ I \ {i0}`),
`b = T_f · Z · p_*`, the weight `∏_{i∉I} ν_i(b_i)`, `D` as an omission product of `G'`,
`P = ∏ G' = D a`, the raw support `det(z,z') = D(b-a)` and `|Ψ^raw| ≤ ηm² ψm`.
Everything is stated over `setup X` (indices `Fin (setup X).K`); the frozen `X`-level sets
`TfTuples`, `ZTuples` are reached through the definitional copies `TfS`, `ZS`. -/

namespace Dirty
namespace R271

open Reg Count

variable (X : Data)

/-- The `T_f` tuple of the row `s` of the column `t`: `b_i` for `i ∉ I`, `1` on `I`. -/
noncomputable def xT (I : Finset (Fin (setup X).K)) (s t : State (setup X)) :
    Fin (setup X).K → ℕ := fun i =>
  if i ∈ I then 1 else ∏ q ∈ (grp s \ grp t).filter (fun q => (setup X).band q = i), vS q

/-- The `Z` tuple of the row `s` of the column `t`: `b_i` for `i ∈ I \ {i0}`, `1` elsewhere. -/
noncomputable def yT (I : Finset (Fin (setup X).K)) (i0 : Fin (setup X).K) (s t : State (setup X)) :
    Fin (setup X).K → ℕ :=
  fun i => if i ∈ I ∧ i ≠ i0 then
    ∏ q ∈ (grp s \ grp t).filter (fun q => (setup X).band q = i), vS q else 1

/-- `TfTuples`, typed over `Fin (setup X).K`. -/
noncomputable def TfS (I : Finset (Fin (setup X).K)) : Finset (Fin (setup X).K → ℕ) := TfTuples X I

/-- `ZTuples`, typed over `Fin (setup X).K`. -/
noncomputable def ZS (I : Finset (Fin (setup X).K)) (i0 : Fin (setup X).K) :
    Finset (Fin (setup X).K → ℕ) := ZTuples X I i0

/-- The mass `∏_{i∉I} (V_i (x_i+1))⁻¹` of a `T_f` tuple. -/
noncomputable def wS (I : Finset (Fin (setup X).K)) (x : Fin (setup X).K → ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((setup X).V i * ((x i : ℝ) + 1))⁻¹

variable {X}

theorem dprod_def (s t : State (setup X)) : Dprod X s t = ∏ q ∈ grp s ∩ grp t, vS q := rfl
theorem aprod_def (s t : State (setup X)) : aprod X s t = ∏ q ∈ grp t \ grp s, vS q := rfl
theorem bprod_def (s t : State (setup X)) : bprod X s t = ∏ q ∈ grp s \ grp t, vS q := rfl

/-- The transversal `(b_i)` of `G_s \ G_t` for joined states. -/
theorem row_trans {s t : State (setup X)} (hj : Joined (setup X) s t) :
    ∃ bs : Fin (setup X).K → (setup X).S,
      (∀ i, bs i ∈ grp s \ grp t ∧ (setup X).band (bs i) = i) ∧
      grp s \ grp t = Finset.univ.image bs ∧
      (∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :=
  exists_transversal _ (card_band_st hj)

section Trans

variable {I : Finset (Fin (setup X).K)} {s t : State (setup X)} {bs : Fin (setup X).K → (setup X).S}

theorem xT_eq (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i})
    (i : Fin (setup X).K) : xT X I s t i = if i ∈ I then 1 else vS (bs i) := by
  unfold xT
  rw [hfil i, Finset.prod_singleton]

theorem yT_eq (i0 : Fin (setup X).K)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i})
    (i : Fin (setup X).K) : yT X I i0 s t i = if i ∈ I ∧ i ≠ i0 then vS (bs i) else 1 := by
  unfold yT
  rw [hfil i, Finset.prod_singleton]

theorem bprod_eq (hband : ∀ i, (setup X).band (bs i) = i)
    (himg : grp s \ grp t = Finset.univ.image bs) :
    bprod X s t = ∏ i, vS (bs i) := by
  rw [bprod_def, himg, Finset.prod_image (fun a _ b _ h => transversal_inj hband h)]

/-- `b = T_f · Z · p_*` (line 801). -/
theorem b_split (i0 : Fin (setup X).K) (hi0 : i0 ∈ I) (hband : ∀ i, (setup X).band (bs i) = i)
    (himg : grp s \ grp t = Finset.univ.image bs)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    bprod X s t = (∏ i, xT X I s t i) * (∏ i, yT X I i0 s t i) * vS (bs i0) := by
  rw [bprod_eq hband himg]
  have key : ∀ i, vS (bs i) =
      xT X I s t i * yT X I i0 s t i * (if i = i0 then vS (bs i0) else 1) := by
    intro i
    rw [xT_eq hfil, yT_eq i0 hfil]
    by_cases hi : i ∈ I
    · by_cases h0 : i = i0
      · subst h0; simp [hi]
      · simp [hi, h0]
    · have h0 : i ≠ i0 := fun h => hi (h ▸ hi0)
      simp [hi, h0]
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq']
  simp

theorem xT_mem (hband : ∀ i, (setup X).band (bs i) = i)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    xT X I s t ∈ TfS X I := by
  have h : ∀ i : Fin (setup X).K,
      xT X I s t i ∈ (if i ∈ I then ({1} : Finset ℕ) else P X i) := by
    intro i
    rw [xT_eq hfil]
    by_cases hi : i ∈ I
    · simp [hi]
    · simp only [hi, ite_false]
      exact vS_mem (hband i)
  exact Fintype.mem_piFinset.2 h

theorem yT_mem (i0 : Fin (setup X).K) (hband : ∀ i, (setup X).band (bs i) = i)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    yT X I i0 s t ∈ ZS X I i0 := by
  have h : ∀ i : Fin (setup X).K,
      yT X I i0 s t i ∈ (if i ∈ I ∧ i ≠ i0 then P X i else ({1} : Finset ℕ)) := by
    intro i
    rw [yT_eq i0 hfil]
    by_cases hi : i ∈ I ∧ i ≠ i0
    · rw [if_pos hi, if_pos hi]
      exact vS_mem (hband i)
    · rw [if_neg hi, if_neg hi]
      exact Finset.mem_singleton_self 1
  exact Fintype.mem_piFinset.2 h

/-- `∏ Z = ∏` over the sites `b_i`, `i ∈ I \ {i0}`. -/
theorem prod_yT (i0 : Fin (setup X).K) (hband : ∀ i, (setup X).band (bs i) = i)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    ∏ i, yT X I i0 s t i =
      ∏ q ∈ (Finset.univ.filter (fun i => i ∈ I ∧ i ≠ i0)).image bs, vS q := by
  rw [Finset.prod_image (fun a _ b _ h => transversal_inj hband h), Finset.prod_filter]
  exact Finset.prod_congr rfl (fun i _ => yT_eq i0 hfil i)

/-- The weight of (eq:summands): `∏_{b ∈ G \ G', band b ∉ I} ν(b) = ∏_{i ∉ I} (V_i (x_i+1))⁻¹`. -/
theorem weight_eq (hband : ∀ i, (setup X).band (bs i) = i)
    (himg : grp s \ grp t = Finset.univ.image bs)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    ∏ p ∈ (grp s \ grp t).filter (fun p => (setup X).band p ∉ I), nu (setup X) p =
      wS X I (xT X I s t) := by
  rw [himg, Finset.filter_image, Finset.prod_image (fun a _ b _ h => transversal_inj hband h)]
  unfold wS
  have hf : Finset.univ.filter (fun i => (setup X).band (bs i) ∉ I) =
      Finset.univ.filter (fun i => i ∉ I) := by
    apply Finset.filter_congr
    intro i _
    rw [hband i]
  rw [hf]
  apply Finset.prod_congr rfl
  intro i hi
  rw [nu_eq, xT_eq hfil, if_neg (Finset.mem_filter.1 hi).2, hband i]

end Trans

/-- `D` is an omission product of `G'` (line 661: `G ∩ G' = G' \ {a_i}`). -/
theorem dprod_omission {s t : State (setup X)} (hj : Joined (setup X) s t) :
    IsOmission X (grp t) (Dprod X s t) := by
  obtain ⟨as, has, himg, _⟩ := exists_transversal (grp t \ grp s) (card_band_ts hj)
  have hmem : ∀ q, q ∈ grp t \ grp s ↔ ∃ i, as i = q := by
    intro q
    rw [himg]
    simp
  refine ⟨as, fun i => ⟨(Finset.mem_sdiff.1 (has i).1).1, (has i).2⟩, ?_⟩
  have key : grp s ∩ grp t = grp t \ Finset.univ.image as := by
    ext q
    have hq := hmem q
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
      true_and] at hq ⊢
    rw [← hq]
    tauto
  show Dprod X s t = ∏ q ∈ (grp t \ Finset.univ.image as : Finset (setup X).S), vS q
  rw [dprod_def, key]

/-- `P = ∏ G' = D a` (line 801). -/
theorem prodG_eq (s t : State (setup X)) :
    ∏ q ∈ grp t, vS q = Dprod X s t * aprod X s t := by
  rw [dprod_def, aprod_def, Finset.inter_comm, Finset.prod_inter_mul_prod_sdiff]

/-- The raw support (eq:kernel): a nonzero raw entry has `det(z,z') = D (b - a)`. -/
theorem det_eq (k : Kern) {s t : State (setup X)} (hk : kRaw X k s t ≠ 0) :
    det (pos s).1 (pos t).1 =
      (Dprod X s t : ℤ) * ((bprod X s t : ℤ) - (aprod X s t : ℤ)) := by
  unfold kRaw PsiRaw env at hk
  by_cases hd : ((Dprod X s t : ℕ) : ℤ) ∣ det (pos s).1 (pos t).1
  · by_cases he : det (pos s).1 (pos t).1 / (Dprod X s t : ℤ) =
        (bprod X s t : ℤ) - (aprod X s t : ℤ)
    · rw [← he, Int.mul_ediv_cancel' hd]
    · simp [he] at hk
  · simp [hd] at hk

/-- `|Ψ^raw| ≤ ηm² ψm` (eq:kernel: `0 < d_0/D ≤ 1` on the support of the indicator). -/
theorem kRaw_le (k : Kern) (ηm ψm : ℝ) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (s t : State (setup X)) : ‖kRaw X k s t‖ ≤ ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψm : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  unfold kRaw PsiRaw
  rw [norm_mul]
  have h1 : ‖(if det (pos s).1 (pos t).1 / (Dprod X s t : ℤ) =
      (bprod X s t : ℤ) - (aprod X s t : ℤ) then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have h2 : ‖((env k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t) : ℝ) : ℂ)‖ ≤
      ηm ^ 2 * ψm := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold env
    split_ifs with hd hind
    · have hd0 : 0 < k.d0 := by linarith [hind.1, hind.2]
      have hD : (0 : ℝ) < (Dprod X s t : ℝ) := by linarith [hind.1]
      have hq : |k.d0 / (Dprod X s t : ℝ)| ≤ 1 := by
        rw [abs_of_pos (div_pos hd0 hD)]
        exact (div_le_one hD).2 hind.1
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_one, mul_one]
      calc |k.d0 / (Dprod X s t : ℝ)| * |k.η ((aprod X s t : ℝ) / k.Y)| *
            |k.η ((bprod X s t : ℝ) / k.Y)| *
            |k.ψ1 (((det (pos s).1 (pos t).1 / (Dprod X s t : ℤ) : ℤ) : ℝ) / k.Y)|
          ≤ 1 * ηm * ηm * ψm := by
            gcongr
            · exact hη _
            · exact hη _
            · exact hψ _
        _ = ηm ^ 2 * ψm := by ring
    · simp only [mul_zero, zero_mul, abs_zero]
      positivity
    · simp only [abs_zero]
      positivity
  calc _ ≤ (ηm ^ 2 * ψm) * 1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = ηm ^ 2 * ψm := mul_one _

end R271
end Dirty
