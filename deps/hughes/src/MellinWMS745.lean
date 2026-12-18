import MsChain

/-!
# Mellin, unit: C2 `MellinW` (node n53), the paper line 863

For `h > 0` and `Re s > 0`, `HasMellin (fun x => (wt h x : ℂ)) s (ker h s)`, with `wt`, `ker` the frozen
`ArcsMSCore.wt`, `ArcsMSCore.ker`. The argument is that of ZetaSum n35 (another stage), written again
here under a fresh namespace with fresh declaration names:
* the ramp `r(x) = 1_{(0,1]}(x) (1 - x)` has transform `1/s - 1/(s+1)` (`hasMellin_one_Ioc`, `hasMellin_cpow_Ioc`);
* `r(x/a)` has transform `a^s (1/s - 1/(s+1))` for `a > 0` (`mellin_comp_mul_left`);
* `w_h(x) = h⁻¹ ((1+h) r(x/(1+h)) - r(x))` pointwise (both sides `0` for `x ≤ 0`; for `x > 0`,
 `a r(x/a) = max(a - x, 0)`);
* so the transform is `h⁻¹ ((1+h)^{s+1} - 1) (1/s - 1/(s+1)) = ((1+h)^{s+1} - 1)/(h s (s+1))`.
-/

namespace ArcsMSC2MW745

open Complex ArcsMSCore Set

/-- The ramp `1_{(0,1]}(x) (1 - x)`. -/
noncomputable def ramp (x : ℝ) : ℂ :=
  (Ioc (0 : ℝ) 1).indicator (fun u : ℝ => 1 - (u : ℂ)) x

/-- Transform of the ramp. -/
lemma ramp_mellin (s : ℂ) (hs : 0 < s.re) :
    HasMellin ramp s (1 / s - 1 / (s + 1)) := by
  have hA := hasMellin_one_Ioc hs
  have hB := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (by linarith : 0 < s.re + 1))
  have hC := hasMellin_sub hA.1 hB.1
  rw [hA.2, hB.2] at hC
  simpa only [ramp, cpow_one, ← indicator_sub] using! hC

/-- Transform of the dilated ramp `x ↦ r(a⁻¹ x)`. -/
lemma ramp_dil_mellin (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (fun x : ℝ => ramp (a⁻¹ * x)) s ((a : ℂ) ^ s * (1 / s - 1 / (s + 1))) := by
  have hr := ramp_mellin s hs
  refine ⟨(MellinConvergent.comp_mul_left (inv_pos.mpr ha)).2 hr.1, ?_⟩
  rw [mellin_comp_mul_left ramp s (inv_pos.mpr ha), hr.2]
  simp only [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le,
    Complex.cpow_neg, inv_inv, smul_eq_mul]

/-- Pointwise value of the ramp. -/
lemma ramp_eq (x : ℝ) :
    ramp x = if 0 < x then (max (1 - x) 0 : ℝ) else 0 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · simp [ramp, mem_Ioc, hx, hx1]
    · have hneg : 1 - x ≤ 0 := by linarith
      simp [ramp, mem_Ioc, hx, hx1, max_eq_right hneg]
  · simp [ramp, mem_Ioc, hx]

/-- Pointwise value of `a r(a⁻¹ x)`. -/
lemma ramp_dil_eq (a x : ℝ) (ha : 0 < a) :
    (a : ℂ) * ramp (a⁻¹ * x) = if 0 < x then (max (a - x) 0 : ℝ) else 0 := by
  rw [ramp_eq]
  have hiff : 0 < a⁻¹ * x ↔ 0 < x := mul_pos_iff_of_pos_left (inv_pos.mpr ha)
  simp only [hiff]
  split_ifs with hx
  · rw [← Complex.ofReal_mul]
    congr 1
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    congr 1
    field_simp
  · simp

/-- `w_h = h⁻¹ ((1+h) r(x/(1+h)) - r(x))` as functions `ℝ → ℂ`. -/
lemma wt_split (h : ℝ) (hh : 0 < h) :
    (fun x : ℝ => (wt h x : ℂ)) =
      (fun x : ℝ => (h : ℂ)⁻¹ * (((1 + h : ℝ) : ℂ) * ramp ((1 + h)⁻¹ * x) - ramp x)) := by
  funext x
  rw [ramp_dil_eq (1 + h) x (by linarith), ramp_eq]
  unfold wt
  split_ifs with hx
  · push_cast
    ring
  · simp

/-- **C2** `MellinW` (n53). -/
theorem mellinW : ArcsMSChain.MellinW := by
  intro h s hh hs
  have ha : 0 < 1 + h := by linarith
  have hr := ramp_mellin s hs
  have hrd := ramp_dil_mellin (1 + h) ha s hs
  have hsc := hasMellin_const_smul hrd.1 (((1 + h : ℝ) : ℂ))
  rw [hrd.2] at hsc
  have hdf := hasMellin_sub hsc.1 hr.1
  rw [hsc.2, hr.2] at hdf
  have hfin := hasMellin_const_smul hdf.1 ((h : ℂ)⁻¹)
  rw [hdf.2] at hfin
  simp only [smul_eq_mul] at hfin
  rw [← wt_split h hh] at hfin
  convert hfin using 1
  have hs0 : s ≠ 0 := by
    intro he
    simp [he] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have ha0 : ((1 + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold ArcsMSCore.ker
  rw [Complex.cpow_add s 1 ha0, Complex.cpow_one]
  field_simp
  ring

end ArcsMSC2MW745
