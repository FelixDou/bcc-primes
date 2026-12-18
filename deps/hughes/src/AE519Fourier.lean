import AE519Measure

open MeasureTheory Set AddCircle Engine Dirty

open scoped Classical

namespace AE519Fourier

abbrev T := AddCircle (1 : ℝ)

noncomputable def arc (L A0 Y : ℝ) : Set T :=
  {x | (AddCircle.equivIco (1:ℝ) 0 x : ℝ) ∈ M1 L A0 Y}

lemma measurable_arc {L A0 Y : ℝ} (hM : MeasurableSet (M1 L A0 Y)) :
    MeasurableSet (arc L A0 Y) := by
  exact hM.preimage (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable)

lemma rep_coe (x : ℝ) :
    (AddCircle.equivIco (1:ℝ) 0 (x : T) : ℝ) = Int.fract x := by
  simp

lemma fourier_real (n : ℤ) (x : ℝ) :
    fourier n (x : T) = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma integral_circle (f : T → ℂ) :
    (∫ x in Ico (0:ℝ) 1, f x) = ∫ x, f x := by
  rw [integral_Ico_eq_integral_Ioc]
  simpa using AddCircle.integral_preimage (1:ℝ) 0 f

lemma integral_subinterval (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ Ico 0 1)
    (f : ℝ → ℂ) : (∫ x in s, f x) = ∫ x in Ico (0:ℝ) 1, s.indicator f x := by
  rw [integral_indicator hs, Measure.restrict_restrict hs, inter_eq_left.mpr hsub]

lemma bridge_nu (L A0 Y : ℝ) (ν n : ℤ) (hM : MeasurableSet (M1nu L A0 Y ν)) :
    cmpNu L A0 Y ν n =
      ∫ x : T, (if (-ν) • x ∈ arc L A0 Y then fourier n x else 0) := by
  rw [cmpNu, integral_subinterval (M1nu L A0 Y ν) hM (fun _ h => ⟨h.1,h.2.1⟩),
    ← integral_circle]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  have hcoe : (-ν) • (x : T) = ((-(ν : ℝ) * x : ℝ) : T) := by
    rw [← AddCircle.coe_zsmul]
    simp
  dsimp only
  rw [hcoe]
  simp only [arc, mem_ofPred_eq, rep_coe]
  by_cases hm : Int.fract (-(ν:ℝ)*x) ∈ M1 L A0 Y
  · have : x ∈ M1nu L A0 Y ν := ⟨hx.1,hx.2,hm⟩
    simp only [if_pos hm, indicator_of_mem this, fourier_real]
  · have : x ∉ M1nu L A0 Y ν := fun h => hm h.2.2
    simp only [if_neg hm, indicator_of_notMem this]

lemma bridge_one (L A0 Y : ℝ) (n : ℤ) (hM : MeasurableSet (M1 L A0 Y)) :
    cmpM1 L A0 Y n = ∫ x : T, (arc L A0 Y).indicator (fourier n) x := by
  rw [cmpM1, integral_subinterval (M1 L A0 Y) hM (fun _ h => ⟨h.1,h.2.1⟩),
    ← integral_circle]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  have hr : (AddCircle.equivIco (1:ℝ) 0 (x : T) : ℝ) = x := by
    rw [AddCircle.equivIco_coe_eq (by simpa using hx)]
  have hm : (x : T) ∈ arc L A0 Y ↔ x ∈ M1 L A0 Y := by
    simp only [arc, mem_ofPred_eq, hr]
  by_cases h : x ∈ M1 L A0 Y
  · simp only [indicator_of_mem h, indicator_of_mem (hm.mpr h), fourier_real]
  · simp only [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hm.mp h'))]

lemma integral_zsmul (n : ℤ) (hn : n ≠ 0) (f : T → ℂ) (hf : Measurable f) :
    (∫ x, f (n • x)) = ∫ x, f x := by
  have hp := MeasureTheory.Measure.measurePreserving_zsmul (volume : Measure T) hn
  have h := MeasureTheory.integral_map (μ := volume) hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

lemma cmpNu_mul (L A0 Y : ℝ) (ν n : ℤ) (hν : ν ≠ 0)
    (hM : MeasurableSet (M1 L A0 Y)) (hNu : MeasurableSet (M1nu L A0 Y ν)) :
    cmpNu L A0 Y ν (-ν*n) = cmpM1 L A0 Y n := by
  rw [bridge_nu _ _ _ _ _ hNu, bridge_one _ _ _ _ hM]
  have heq : (fun x : T => if (-ν) • x ∈ arc L A0 Y then fourier (-ν*n) x else 0) =
      fun x : T => (arc L A0 Y).indicator (fourier n) ((-ν) • x) := by
    funext x
    have hf : fourier (-ν*n) x = fourier n ((-ν) • x) := by
      simp only [fourier_apply, ← mul_smul]
      rw [mul_comm]
    simp only [indicator, hf]
  rw [heq]
  exact integral_zsmul (-ν) (neg_ne_zero.mpr hν) _
    ((fourier n).continuous.measurable.indicator (measurable_arc hM))

lemma fourier_add_arg (n : ℤ) (x y : T) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

lemma shift_killed (ν : ℤ) (hν : ν ≠ 0) : (-ν) • ((1/(ν:ℝ) : ℝ) : T) = 0 := by
  rw [← AddCircle.coe_zsmul]
  have h : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  simp only [zsmul_eq_mul, Int.cast_neg]
  rw [neg_mul, mul_one_div_cancel h]
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨-1, by simp⟩

lemma fourier_shift_ne (ν n : ℤ) (hν : ν ≠ 0) (hn : ¬ ν ∣ n) :
    fourier n ((1/(ν:ℝ) : ℝ) : T) ≠ 1 := by
  intro he
  have hzero : n • ((1/(ν:ℝ) : ℝ) : T) = 0 := by
    apply AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)
    apply Subtype.ext
    simpa only [fourier_apply, AddCircle.toCircle_zero, Circle.coe_one] using he
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨k,hk⟩ := hzero
  have hνr : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  have hreal : (n:ℝ) = (ν:ℝ)*k := by
    simp only [zsmul_eq_mul, mul_one, mul_one_div] at hk
    have := (div_eq_iff hνr).mp hk.symm
    nlinarith
  apply hn
  exact ⟨k, by exact_mod_cast hreal⟩

lemma cmpNu_zero (L A0 Y : ℝ) (ν n : ℤ) (hν : ν ≠ 0) (hn : ¬ ν ∣ n)
    (hNu : MeasurableSet (M1nu L A0 Y ν)) : cmpNu L A0 Y ν n = 0 := by
  rw [bridge_nu _ _ _ _ _ hNu]
  let f : T → ℂ := fun x => if (-ν) • x ∈ arc L A0 Y then fourier n x else 0
  let t : T := ((1/(ν:ℝ) : ℝ) : T)
  have hshift (x : T) : f (x+t) = fourier n t * f x := by
    dsimp only [f]
    rw [zsmul_add, shift_killed ν hν, add_zero, fourier_add_arg]
    split_ifs <;> ring
  have hi := integral_add_right_eq_self (μ := volume) f t
  simp_rw [hshift, integral_const_mul] at hi
  have hz : (fourier n t - 1) * (∫ x, f x) = 0 := by
    rw [sub_mul, one_mul, hi, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fourier_shift_ne ν n hν hn))

end AE519Fourier
