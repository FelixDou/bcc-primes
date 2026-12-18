import RootImZero479

namespace Rev489
open Reg Count Dirty Engine EngineRoot Matrix

/-- Independent reviewer check of the frozen `RootDecomp479.ImZero`. -/
theorem imZero : RootDecomp479.ImZero := by
  intro X k L A0 ν A B R
  unfold momentA
  have hP : ((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R).IsHermitian :=
    (Matrix.isHermitian_mul_conjTranspose_self (AAnu X k L A0 ν A B)).pow R
  have hdiag : ∀ x, (((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R) x x).im = 0 := by
    intro x
    exact Complex.conj_eq_iff_im.mp (hP.apply x x)
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.im_sum]
  simp [hdiag]

end Rev489
