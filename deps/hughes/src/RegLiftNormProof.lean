import RegFibres
import RegCompression

namespace Reg
open Matrix

theorem FB_selfadjoint (D : Setup) (B : ℕ) : (FB D B)ᴴ = FB D B := by
  classical
  ext q q'
  by_cases h : q = q'
  · subst q'
    simp only [FB, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [FB, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h]

theorem liftnorm_main (hLift : Lift) (hGrade : LiftGrading) : LiftNorm := by
  classical
  intro D AAA St I B c hM
  let T := iota D
  let M := MSI D AAA St I
  let P : Quad D → Prop := fun q => (exc q).card ≤ B
  let J := inclusion P
  have hco : T * Tᴴ = 1 := (hLift D AAA).2
  have hA : ASI D AAA St I = T * M * Tᴴ := (hLift D AAA).1 St I
  have hg : PiB D B * T = T * FB D B := hGrade D B
  have hga : Tᴴ * PiB D B = FB D B * Tᴴ := by
    have h := congrArg Matrix.conjTranspose hg
    simpa only [Matrix.conjTranspose_mul, PiB_selfadjoint, FB_selfadjoint] using h
  have hj : J * Jᴴ = FB D B := inclusion_range P
  have hm : Jᴴ * M * J = MB D AAA St I B := inclusion_restrict P M
  have heq : PiB D B * ASI D AAA St I * PiB D B =
      (T * J) * MB D AAA St I B * (T * J)ᴴ := by
    rw [hA]
    calc
      _ = (PiB D B * T) * M * (Tᴴ * PiB D B) := by simp only [Matrix.mul_assoc]
      _ = (T * FB D B) * M * (FB D B * Tᴴ) := by rw [hg, hga]
      _ = (T * J) * (Jᴴ * M * J) * (T * J)ᴴ := by
        rw [← hj, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hm]
  rw [heq]
  exact compression_bound T hco P (MB D AAA St I B) c hM

end Reg
