import R271Data
import CountT1
import RawResidue
import RawSep
import RawFactor

/-! Lines 801-806 for two rows of one column: if the column state passes
(eq:sep) at the tuple `T_f` (it is outside the exceptional set `E` of `Test2`), two rows with the
same `T_f` tuple and the same `p_* = b_{i_*}` have the same omitted sites `G' \ G` and the same
arriving sites `G \ G'`. Steps: representation `z = j w + h z'` (T1, n4), residue `p_* | h₁ - h₂`
(RawResidue), separation `D₁Z₁ = D₂Z₂` (RawSep, against the frozen `Test2`), unique factorization
(RawFactor's generic `prod_inj`, `split_eq`). -/

namespace Dirty
namespace R271

open Reg Count

variable {X : Data}

/-- The separation property that `Test2` gives outside its exceptional set `E` (RawSep), over
`setup X`. -/
def SepProp (X : Data) (I : Finset (Fin (setup X).K)) (hI : I.Nonempty) (t : State (setup X))
    (E : Finset (Fin (setup X).K → ℕ)) : Prop :=
  ∀ x ∈ TfS X I, x ∉ E → ∀ p : ℕ, Real.exp (X.w (I.max' hI)) < p →
    ∀ (P h1 h2 : ℤ) (Dd1 Dd2 : ℕ) (y1 y2 : Fin (setup X).K → ℕ),
      IsOmission X (grp t) Dd1 → IsOmission X (grp t) Dd2 →
      y1 ∈ ZS X I (I.max' hI) → y2 ∈ ZS X I (I.max' hI) →
      ((1 : ℝ) / 16 ≤ h1 + ((P - ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
          * rz X t ∧
        (h1 : ℝ) + ((P - ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
          * rz X t ≤ 16) →
      ((1 : ℝ) / 16 ≤ h2 + ((P - ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
          * rz X t ∧
        (h2 : ℝ) + ((P - ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
          * rz X t ≤ 16) →
      (p : ℤ) ∣ h1 - h2 → Dd1 * ∏ i, y1 i = Dd2 * ∏ i, y2 i

/-- `Test2` at the column state gives the exceptional set with its weight bound and `SepProp`. -/
theorem sepS (t : State (setup X)) (h2 : Test2 X t) (I : Finset (Fin (setup X).K))
    (hI : I.Nonempty) :
    ∃ E ⊆ TfS X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * (setup X).V i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧ SepProp X I hI t E := by
  obtain ⟨E, hEsub, hEw, hE⟩ := RawProto.sep_window X t h2 I hI
  exact ⟨E, hEsub, hEw, hE⟩

/-- A site outside `A` does not divide `∏ A` (disjoint bands). -/
theorem not_dvd_prodS (hB : BandHyp X) (A : Finset (setup X).S) (q : (setup X).S) (hq : q ∉ A) :
    ¬ (vS q ∣ ∏ r ∈ A, vS r) := by
  intro hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff (vS_prime q).prime _).1 hd
  have := (Nat.prime_dvd_prime_iff_eq (vS_prime q) (vS_prime r)).1 hqr
  exact hq (vS_injective hB this ▸ hr)

/-- Unique factorization (line 806): `D₁Z₁ = D₂Z₂` with `Dₖ = ∏ (Gₖ ∩ G')` and `Zₖ = ∏ Sₖ`,
`Sₖ` off `G'`, forces `G₁ ∩ G' = G₂ ∩ G'` and `S₁ = S₂`. -/
theorem dz_splitS (hB : BandHyp X) (s1 s2 t : State (setup X)) (S1 S2 : Finset (setup X).S)
    (hS1 : Disjoint S1 (grp t)) (hS2 : Disjoint S2 (grp t))
    (h : Dprod X s1 t * (∏ q ∈ S1, vS q) = Dprod X s2 t * (∏ q ∈ S2, vS q)) :
    grp s1 ∩ grp t = grp s2 ∩ grp t ∧ S1 = S2 := by
  have d1 : Disjoint (grp s1 ∩ grp t) S1 :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right hS1.symm
  have d2 : Disjoint (grp s2 ∩ grp t) S2 :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right hS2.symm
  rw [dprod_def, dprod_def, ← Finset.prod_union d1, ← Finset.prod_union d2] at h
  exact RawProto.split_eq (grp t) _ _ S1 S2 Finset.inter_subset_right Finset.inter_subset_right
    hS1 hS2 (RawProto.prod_inj vS _ _ (vS_injective hB) vS_prime h)

/-- Lines 801-806 for two rows `s₁, s₂` of the column `t`. -/
theorem sep_rows (h4 : Count.T1) (hB : BandHyp X) (I : Finset (Fin (setup X).K))
    (hI : I.Nonempty) (t : State (setup X)) (E : Finset (Fin (setup X).K → ℕ))
    (hE : SepProp X I hI t E) {s1 s2 : State (setup X)}
    (hj1 : Joined (setup X) s1 t) (hj2 : Joined (setup X) s2 t)
    (hd1 : det (pos s1).1 (pos t).1 =
      (Dprod X s1 t : ℤ) * ((bprod X s1 t : ℤ) - (aprod X s1 t : ℤ)))
    (hd2 : det (pos s2).1 (pos t).1 =
      (Dprod X s2 t : ℤ) * ((bprod X s2 t : ℤ) - (aprod X s2 t : ℤ)))
    {ps : (setup X).S} (hps1 : ps ∈ grp s1 \ grp t) (hps2 : ps ∈ grp s2 \ grp t)
    (hband : (setup X).band ps = I.max' hI)
    (hline : (setup X).line (pos s1) ps = (setup X).line (pos s2) ps)
    (hx : xT X I s1 t = xT X I s2 t) (hxE : xT X I s1 t ∉ E) :
    grp t \ grp s1 = grp t \ grp s2 ∧ grp s1 \ grp t = grp s2 \ grp t := by
  have hi0 : I.max' hI ∈ I := I.max'_mem hI
  obtain ⟨b1, hb1, himg1, hfil1⟩ := row_trans hj1
  obtain ⟨b2, hb2, himg2, hfil2⟩ := row_trans hj2
  have hband1 : ∀ i, (setup X).band (b1 i) = i := fun i => (hb1 i).2
  have hband2 : ∀ i, (setup X).band (b2 i) = i := fun i => (hb2 i).2
  have hp1 : b1 (I.max' hI) = ps := by
    have hm : ps ∈ (grp s1 \ grp t).filter (fun p => (setup X).band p = I.max' hI) :=
      Finset.mem_filter.2 ⟨hps1, hband⟩
    rw [hfil1] at hm
    exact (Finset.mem_singleton.1 hm).symm
  have hp2 : b2 (I.max' hI) = ps := by
    have hm : ps ∈ (grp s2 \ grp t).filter (fun p => (setup X).band p = I.max' hI) :=
      Finset.mem_filter.2 ⟨hps2, hband⟩
    rw [hfil2] at hm
    exact (Finset.mem_singleton.1 hm).symm
  -- positions, companion, representation (T1) and ratio windows (line 650)
  have hz' : (pos t).1 ∈ X.Zz.points := (pos t).2
  have hz1 : (pos s1).1 ∈ X.Zz.points := (pos s1).2
  have hz2 : (pos s2).1 ∈ X.Zz.points := (pos s2).2
  have hw : det (pos t).1 (X.W.w (pos t)) = 1 := X.W.det_one (pos t)
  obtain ⟨h1, hzr1, hr1⟩ := h4.1 X.ρ X.Zz (pos t).1 hz' (X.W.w (pos t)) hw
    (det (pos t).1 (pos s1).1) (pos s1).1 hz1 rfl
  obtain ⟨h2, hzr2, hr2⟩ := h4.1 X.ρ X.Zz (pos t).1 hz' (X.W.w (pos t)) hw
    (det (pos t).1 (pos s2).1) (pos s2).1 hz2 rfl
  have hwin1 := X.Zz.ratio_bounds (pos t).1 hz' (pos s1).1 hz1
  have hwin2 := X.Zz.ratio_bounds (pos t).1 hz' (pos s2).1 hz2
  have hrz : rz X t = r X.ρ (pos t).1 (X.W.w (pos t)) := rfl
  -- j = P - (D Z) p_* T_f (line 801)
  have hP1 := prodG_eq s1 t
  have hP2 := prodG_eq s2 t
  have hbs1 := b_split (I.max' hI) hi0 hband1 himg1 hfil1
  have hbs2 := b_split (I.max' hI) hi0 hband2 himg2 hfil2
  rw [hp1] at hbs1
  rw [hp2, ← hx] at hbs2
  have hj1' : det (pos t).1 (pos s1).1 = ((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
      ((Dprod X s1 t * ∏ i, yT X I (I.max' hI) s1 t i : ℕ) : ℤ) * (vS ps : ℤ) *
        ((∏ i, xT X I s1 t i : ℕ) : ℤ) := by
    have e : det (pos t).1 (pos s1).1 = - det (pos s1).1 (pos t).1 := by simp only [det]; ring
    rw [e, hd1, hP1, hbs1]
    push_cast
    ring
  have hj2' : det (pos t).1 (pos s2).1 = ((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
      ((Dprod X s2 t * ∏ i, yT X I (I.max' hI) s2 t i : ℕ) : ℤ) * (vS ps : ℤ) *
        ((∏ i, xT X I s1 t i : ℕ) : ℤ) := by
    have e : det (pos t).1 (pos s2).1 = - det (pos s2).1 (pos t).1 := by simp only [det]; ring
    rw [e, hd2, hP2, hbs2]
    push_cast
    ring
  -- residue (line 802): p_* ∣ h₁ - h₂
  have hnP : ¬ ((vS ps : ℕ) : ℤ) ∣ ((∏ q ∈ grp t, vS q : ℕ) : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact not_dvd_prodS hB (grp t) ps (Finset.mem_sdiff.1 hps1).2
  have hres : ((vS ps : ℕ) : ℤ) ∣ h1 - h2 :=
    RawProto.residue_line (vS ps) (vS_prime ps) (pos t).1 (X.W.w (pos t)) (pos s1).1 (pos s2).1
      (det (pos t).1 (pos s1).1) (det (pos t).1 (pos s2).1) h1 h2 ((∏ q ∈ grp t, vS q : ℕ) : ℤ)
      hw hzr1 hzr2 hline
      ⟨-(((Dprod X s1 t * ∏ i, yT X I (I.max' hI) s1 t i : ℕ) : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ)), by rw [hj1']; ring⟩
      ⟨-(((Dprod X s2 t * ∏ i, yT X I (I.max' hI) s2 t i : ℕ) : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ)), by rw [hj2']; ring⟩
      hnP
  -- separation (lines 803-805)
  have hgt : Real.exp (X.w (I.max' hI)) < (vS ps : ℝ) := by
    have := vS_gt hB ps
    rw [hband] at this
    exact this
  have win1 : (1 : ℝ) / 16 ≤ h1 + ((((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
        ((Dprod X s1 t * ∏ i, yT X I (I.max' hI) s1 t i : ℕ) : ℤ) * (vS ps : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ) : ℤ) : ℝ) * rz X t ∧
      (h1 : ℝ) + ((((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
        ((Dprod X s1 t * ∏ i, yT X I (I.max' hI) s1 t i : ℕ) : ℤ) * (vS ps : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ) : ℤ) : ℝ) * rz X t ≤ 16 := by
    rw [← hj1', hrz, hr1]
    exact hwin1
  have win2 : (1 : ℝ) / 16 ≤ h2 + ((((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
        ((Dprod X s2 t * ∏ i, yT X I (I.max' hI) s2 t i : ℕ) : ℤ) * (vS ps : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ) : ℤ) : ℝ) * rz X t ∧
      (h2 : ℝ) + ((((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
        ((Dprod X s2 t * ∏ i, yT X I (I.max' hI) s2 t i : ℕ) : ℤ) * (vS ps : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ) : ℤ) : ℝ) * rz X t ≤ 16 := by
    rw [← hj2', hrz, hr2]
    exact hwin2
  have hsep := hE (xT X I s1 t) (xT_mem hband1 hfil1) hxE (vS ps) hgt
    ((∏ q ∈ grp t, vS q : ℕ) : ℤ) h1 h2 (Dprod X s1 t) (Dprod X s2 t)
    (yT X I (I.max' hI) s1 t) (yT X I (I.max' hI) s2 t)
    (dprod_omission hj1) (dprod_omission hj2)
    (yT_mem (I.max' hI) hband1 hfil1) (yT_mem (I.max' hI) hband2 hfil2) win1 win2 hres
  -- factorization (line 806)
  rw [prod_yT (I.max' hI) hband1 hfil1, prod_yT (I.max' hI) hband2 hfil2] at hsep
  have hsub1 : (Finset.univ.filter (fun i => i ∈ I ∧ i ≠ I.max' hI)).image b1 ⊆ grp s1 \ grp t := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq
    exact (hb1 i).1
  have hsub2 : (Finset.univ.filter (fun i => i ∈ I ∧ i ≠ I.max' hI)).image b2 ⊆ grp s2 \ grp t := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq
    exact (hb2 i).1
  have hdis : ∀ S : Finset (setup X).S, ∀ s : State (setup X), S ⊆ grp s \ grp t →
      Disjoint S (grp t) := by
    intro S s hS
    rw [Finset.disjoint_left]
    intro q hq hqt
    exact (Finset.mem_sdiff.1 (hS hq)).2 hqt
  obtain ⟨hC, hZ⟩ := dz_splitS hB s1 s2 t _ _ (hdis _ s1 hsub1) (hdis _ s2 hsub2) hsep
  constructor
  · ext q
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hqt, hq1⟩
      refine ⟨hqt, fun hq2 => hq1 ?_⟩
      have : q ∈ grp s2 ∩ grp t := Finset.mem_inter.2 ⟨hq2, hqt⟩
      rw [← hC] at this
      exact (Finset.mem_inter.1 this).1
    · rintro ⟨hqt, hq2⟩
      refine ⟨hqt, fun hq1 => hq2 ?_⟩
      have : q ∈ grp s1 ∩ grp t := Finset.mem_inter.2 ⟨hq1, hqt⟩
      rw [hC] at this
      exact (Finset.mem_inter.1 this).1
  · have hbb : b1 = b2 := by
      funext i
      by_cases hi : i ∈ I
      · by_cases h0 : i = I.max' hI
        · rw [h0, hp1, hp2]
        · have hm : b1 i ∈ (Finset.univ.filter (fun i => i ∈ I ∧ i ≠ I.max' hI)).image b1 :=
            Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h0⟩, rfl⟩
          rw [hZ] at hm
          obtain ⟨j, _, hbj⟩ := Finset.mem_image.1 hm
          have hji : j = i := by rw [← hband2 j, hbj, hband1 i]
          rw [← hbj, hji]
      · have e1 := xT_eq (I := I) hfil1 i
        have e2 := xT_eq (I := I) hfil2 i
        rw [if_neg hi] at e1 e2
        have hv : vS (b1 i) = vS (b2 i) := by rw [← e1, ← e2, hx]
        exact site_ext (by rw [hband1, hband2]) hv
    rw [himg1, himg2, hbb]

end R271
end Dirty
