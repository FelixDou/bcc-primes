import DirtyT3
import CountT1
namespace Dirty.P268
open Reg Count

theorem V_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  unfold Vb
  positivity

theorem env_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hη0 : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  unfold env
  split_ifs with hd hs
  · have hdpos : 0 < (Dd : ℝ) := by linarith [hs.1, hs.2]
    have hscale : |k.d0 / Dd| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hs.2]) hdpos.le)]
      exact (div_le_one hdpos).2 hs.1
    simp only [mul_one, abs_mul]
    calc |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| *
            |k.η ((b : ℝ) / k.Y)| * |k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)|
        ≤ 1 * ηm * ηm * ψm := by gcongr; exact hη _; exact hη _; exact hψ _
      _ = ηm ^ 2 * ψm := by ring
  · simp; positivity
  · simp; positivity

theorem raw_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : ‖PsiRaw k z z' Dd a b‖ ≤ ηm ^ 2 * ψm := by
  unfold PsiRaw
  split_ifs
  · simpa using env_bound k ηm ψm hη hψ z z' Dd a b
  · simp; exact mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (hψ 0))

theorem raw_det (k : Kern) (z z' : Vec) (Dd a b : ℕ)
    (h : PsiRaw k z z' Dd a b ≠ 0) : det z z' = (Dd : ℤ) * ((b : ℤ) - a) := by
  have hd : (Dd : ℤ) ∣ det z z' := by
    by_contra hh
    simp [PsiRaw, env, hh] at h
  have ht : det z z' / Dd = (b : ℤ) - a := by
    by_contra hh
    simp [PsiRaw, hh] at h
  rw [← ht]
  exact (Int.mul_ediv_cancel' hd).symm

theorem det_antisymm (z w : Vec) : det z w = -det w z := by
  unfold det; ring
end Dirty.P268
