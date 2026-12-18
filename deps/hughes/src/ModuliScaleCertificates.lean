import Mathlib
namespace ModuliAuxScaleCertificates

lemma cube_certificate (u : ℝ) : u^3 - (2*u)^2 = u^2*(u-4) := by ring

lemma cube_above_square {u : ℝ} (hu : 4 <= u) : (2*u)^2 <= u^3 := by
  have h := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu)
  rw [<- cube_certificate] at h
  linarith

lemma quarter_certificate (r : ℝ) : (1/4 : ℝ)-r = 3/20+(1/10-r) := by ring

lemma saving_certificate (a r : ℝ) : -a-(r-a-1) = 9/10+(1/10-r) := by ring

lemma saving {a r : ℝ} (hr : r <= 1/10) : r-a-1 <= -a := by
  have h : 0 <= (9/10 : ℝ)+(1/10-r) := by linarith
  rw [<- saving_certificate a r] at h
  linarith

end ModuliAuxScaleCertificates
