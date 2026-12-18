import ZsRoute

namespace MellinW698
open Complex ArcsZSRoute Set

noncomputable def triangle (x : ℝ) : ℂ :=
  (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => 1 - (t : ℂ)) x

lemma triangle_transform (s : ℂ) (hs : 0 < s.re) :
    HasMellin triangle s (1 / s - 1 / (s + 1)) := by
  have h0 := hasMellin_one_Ioc hs
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (by linarith : 0 < s.re + 1))
  have h := hasMellin_sub h0.1 h1.1
  rw [h0.2, h1.2] at h
  simpa only [triangle, cpow_one, ← indicator_sub] using! h

lemma triangle_scale (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (fun x : ℝ => triangle (a⁻¹ * x)) s
      ((a : ℂ) ^ s * (1 / s - 1 / (s + 1))) := by
  have ht := triangle_transform s hs
  refine ⟨(MellinConvergent.comp_mul_left (inv_pos.mpr ha)).2 ht.1, ?_⟩
  rw [mellin_comp_mul_left triangle s (inv_pos.mpr ha), ht.2]
  simp only [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le,
    Complex.cpow_neg, inv_inv, smul_eq_mul]

lemma triangle_value (x : ℝ) :
    triangle x = if 0 < x then (max (1 - x) 0 : ℝ) else 0 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · simp [triangle, mem_Ioc, hx, hx1, max_eq_left (by linarith : 0 ≤ 1 - x)]
    · have : 1 - x ≤ 0 := by linarith
      simp [triangle, mem_Ioc, hx, hx1, max_eq_right this]
  · simp [triangle, mem_Ioc, hx]

lemma triangle_scaled_value (a x : ℝ) (ha : 0 < a) :
    (a : ℂ) * triangle (a⁻¹ * x) =
      if 0 < x then (max (a - x) 0 : ℝ) else 0 := by
  rw [triangle_value]
  have hpos : 0 < a⁻¹ * x ↔ 0 < x := mul_pos_iff_of_pos_left (inv_pos.mpr ha)
  simp only [hpos]
  split_ifs with hx
  · rw [← Complex.ofReal_mul]
    congr 1
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    congr 1
    field_simp
  · simp

lemma cutoff_decomposition (h : ℝ) (hh : 0 < h) :
    (fun x : ℝ => (wt h x : ℂ)) =
      (fun x : ℝ => (h : ℂ)⁻¹ *
        (((1 + h : ℝ) : ℂ) * triangle ((1 + h)⁻¹ * x) - triangle x)) := by
  funext x
  rw [triangle_scaled_value (1 + h) x (by linarith), triangle_value]
  unfold wt
  split_ifs with hx
  · push_cast
    ring
  · simp

 theorem main : ArcsZSRoute.MellinW := by
  intro h s hh hs
  have ha : 0 < 1 + h := by linarith
  have ht := triangle_transform s hs
  have ht' := triangle_scale (1 + h) ha s hs
  have hm := hasMellin_const_smul ht'.1 (((1 + h : ℝ) : ℂ))
  rw [ht'.2] at hm
  have hd := hasMellin_sub hm.1 ht.1
  rw [hm.2, ht.2] at hd
  have hf := hasMellin_const_smul hd.1 ((h : ℂ)⁻¹)
  rw [hd.2] at hf
  simp only [smul_eq_mul] at hf
  rw [← cutoff_decomposition h hh] at hf
  convert hf using 1
  have hz : s ≠ 0 := by
    intro he
    simp [he] at hs
  have hz1 : s + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hac : ((1 + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold ker
  rw [Complex.cpow_add s 1 hac, Complex.cpow_one]
  field_simp
  ring

end MellinW698
