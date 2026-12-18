import MajFoldPlan

/-!
Proof of the frozen `ArcsFold.ArcsMJ.AdmConj` (the paper lines 1055-1057).

From Adm: M <= M1 <= M2 <= 2M, so 0 <= M, and every m in the window (M1, M2] is a
positive integer. There conj(m^(iv)) = m^(-iv); the Moebius value is an integer and
the indicator is 0 or 1, so conjugation fixes both. Take v' = -v, g0' = conj o g0.
-/

namespace Op844AdmC

open Complex ArcsFold.ArcsAL

/-- conj(r^(iv)) = r^(i(-v)) for a positive real r. -/
lemma conj_rpow_I (r : ℝ) (hr : 0 < r) (v : ℝ) :
    (starRingEnd ℂ) ((r : ℂ) ^ ((v : ℂ) * I)) = (r : ℂ) ^ (((-v : ℝ) : ℂ) * I) := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_pos.ne
  have h := Complex.conj_cpow (r : ℂ) (((-v : ℝ) : ℂ) * I) harg
  rw [Complex.conj_ofReal] at h
  rw [h]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The window of Adm lies in the positive reals. -/
lemma window_pos {M M1 M2 : ℝ} (hM1 : M ≤ M1) (h12 : M1 ≤ M2) (hM2 : M2 ≤ 2 * M)
    {m : ℤ} (hm : M1 < (m : ℝ)) : (0 : ℝ) < (m : ℝ) := by
  have hM : 0 ≤ M := by linarith
  linarith

lemma intCast_eq_ofReal (m : ℤ) : (m : ℂ) = (((m : ℝ)) : ℂ) := by
  push_cast
  rfl

theorem admConj : ArcsFold.ArcsMJ.AdmConj := by
  intro x κ M α _hM hα
  obtain ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg, hrep⟩ := hα
  refine ⟨-v, M1, M2, fun n => (starRingEnd ℂ) (g0 n), by rwa [abs_neg], hM1, h12, hM2,
    fun n => by rw [Complex.norm_conj]; exact hg n, fun m => ?_⟩
  show (starRingEnd ℂ) (α m) = _
  rw [hrep m]
  by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hpos := window_pos hM1 h12 hM2 hc.1
    have hcp : (starRingEnd ℂ) ((m : ℂ) ^ ((v : ℂ) * I)) = (m : ℂ) ^ (((-v : ℝ) : ℂ) * I) := by
      rw [intCast_eq_ofReal]
      exact conj_rpow_I (m : ℝ) hpos v
    have hind : ∀ P : Prop, ∀ [Decidable P],
        (starRingEnd ℂ) (if P then (1 : ℂ) else 0) = (if P then (1 : ℂ) else 0) := by
      intro P _
      split_ifs <;> simp
    rw [map_mul, map_mul, map_mul, hcp, hind, map_intCast]
  · rw [ite_eq_right hc, ite_eq_right hc, map_zero]

end Op844AdmC
