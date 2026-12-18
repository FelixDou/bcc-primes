import RootEdgeKernelSums487

namespace KernelScalars532
open Count Dirty RootEdge487

lemma env_bound (k : Kern) (ηm ψm : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm) (z w : Vec) :
    |env k z w D a b| ≤ ηm ^ 2 * max ψm 0 := by
  have hη0 : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψ0 : 0 ≤ max ψm 0 := le_max_right _ _
  have hDr : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  unfold env
  split_ifs with hd hw
  · have hd0 : 0 ≤ k.d0 / D := by apply div_nonneg <;> linarith [hw.2]
    have hd1 : k.d0 / D ≤ 1 := (div_le_one hDr).mpr hw.1
    simp only [mul_one, abs_mul, abs_of_nonneg hd0]
    calc
      k.d0 / D * |k.η (a / k.Y)| * |k.η (b / k.Y)| *
          |k.ψ1 (((det z w / D : ℤ) : ℝ) / k.Y)| ≤
        1 * ηm * ηm * max ψm 0 := by
          exact mul_le_mul (mul_le_mul (mul_le_mul hd1 (hη _) (abs_nonneg _) (by norm_num))
            (hη _) (abs_nonneg _) (by positivity))
            ((hψ _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      _ = ηm ^ 2 * max ψm 0 := by ring
  · simp
    positivity
  · simp
    positivity

lemma env_nonzero (k : Kern) (D a b : ℕ) (z w : Vec)
    (h : env k z w D a b ≠ 0) :
    (D : ℤ) ∣ det z w ∧ k.ψ1 (((det z w / D : ℤ) : ℝ) / k.Y) ≠ 0 := by
  have hd : (D : ℤ) ∣ det z w := by
    by_contra hn
    simp [env, hn] at h
  refine ⟨hd, ?_⟩
  intro hp
  apply h
  simp only [env, if_pos hd, hp, mul_zero]

lemma raw_bound (k : Kern) (ηm ψm : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm) (z w : Vec) :
    ‖PsiRaw k z w D a b‖ ≤ ηm ^ 2 * max ψm 0 := by
  unfold PsiRaw
  split_ifs
  · simpa using env_bound k ηm ψm D a b hD hη hψ z w
  · simp
    positivity

lemma raw_nonzero (k : Kern) (D a b : ℕ) (z w : Vec)
    (h : PsiRaw k z w D a b ≠ 0) : det z w = (D : ℤ) * ((b : ℤ) - a) := by
  have he : env k z w D a b ≠ 0 := by
    intro hz
    simp [PsiRaw, hz] at h
  have hd := (env_nonzero k D a b z w he).1
  have hq : det z w / D = (b : ℤ) - a := by
    by_contra hh
    simp [PsiRaw, hh] at h
  rw [← hq]
  exact (Int.mul_ediv_cancel' hd).symm

lemma comp_bound (k : Kern) (ηm ψm C : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm)
    (hC : 0 ≤ C) (hc : ∀ n, ‖k.cmp n‖ ≤ C) (z w : Vec) :
    ‖PsiComp k z w D a b‖ ≤ (ηm ^ 2 * max ψm 0) * C := by
  rw [PsiComp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (env_bound k ηm ψm D a b hD hη hψ z w) (hc _) (norm_nonneg _) (by positivity)

lemma comp_support (k : Kern) (T0 : ℝ) (D a b : ℕ) (hY : 1 ≤ k.Y)
    (hψ : ∀ t, T0 < |t| → k.ψ1 t = 0) (z w : Vec)
    (h : PsiComp k z w D a b ≠ 0) :
    (D : ℤ) ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ max T0 0 * k.Y := by
  have he : env k z w D a b ≠ 0 := by
    intro hz
    simp [PsiComp, hz] at h
  obtain ⟨hd, hp⟩ := env_nonzero k D a b z w he
  refine ⟨hd, ?_⟩
  have hb : |(((det z w / D : ℤ) : ℝ) / k.Y)| ≤ max T0 0 := by
    have : |(((det z w / D : ℤ) : ℝ) / k.Y)| ≤ T0 := le_of_not_gt (fun ht => hp (hψ _ ht))
    exact this.trans (le_max_left _ _)
  rw [abs_div, abs_of_pos (by linarith : 0 < k.Y)] at hb
  exact (div_le_iff₀ (by linarith : 0 < k.Y)).mp hb

end KernelScalars532
