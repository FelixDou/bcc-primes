import MainM1

/-!
Proof of the frozen `MainM1.M1`: `(A_ω A_ωᴴ) ^ R` is positive semidefinite, so each
`star u_ω ⬝ᵥ ((A_ω A_ωᴴ) ^ R *ᵥ u_ω)` is `≥ 0` in the order of `ℂ`; the sum keeps this and so does the
factor `(card Ω)⁻¹`, a nonnegative real. `0 ≤ z` in `ℂ` is `0 ≤ z.re ∧ 0 = z.im`.
-/

open Matrix
open scoped ComplexOrder

namespace MainM1

theorem moment_nonneg (D : Reg.Setup) (AAA : Matrix (Reg.State D) (Reg.State D) ℂ) (R : ℕ) :
    0 ≤ Reg.moment D AAA R := by
  unfold Reg.moment
  refine mul_nonneg ?_ (Finset.sum_nonneg fun ω _ => ?_)
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact ((posSemidef_self_mul_conjTranspose _).pow R).dotProduct_mulVec_nonneg _

theorem m1 : M1 := by
  intro D AAA R
  have h := Complex.nonneg_iff.mp (moment_nonneg D AAA R)
  exact ⟨h.2.symm, h.1⟩

end MainM1
