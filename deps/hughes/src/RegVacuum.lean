import RegDefs

/-!
# T2 (lem:vacuum, the paper lines 696-704), frozen statements. Imports `RegDefs` by name.
-/

namespace Reg

open Matrix

/-- T2, first part (line 697): `M_R = ⟨u, (A A^*)^R u⟩` for every `R`, for every `Setup` and every
complex matrix `AAA` on states such that a nonzero `AAA(s,t)` forces the lines of `z_s` and `z_t` to
agree at every site of `G_s ∩ G_t` (`LinesAgree`, line 701). -/
def VacuumIdentity : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), LinesAgree D AAA →
    ∀ R : ℕ, moment D AAA R = star (bu D) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ bu D)

/-- T2, second part (line 703), with `ν_i(p) = (V_i (p+1))^{-1}` and the hypotheses `V_i ≥ 0` and
`∑_{p ∈ P_i} ν_i(p) ≤ 1` of line 640: `‖u‖² = ∑_G ∏_i ((J+1)! ∏_{p ∈ G_i} ν_i(p))
≤ ∏_i (∑_{p ∈ P_i} ν_i(p))^{J+1} ≤ 1`, hence `‖u‖ ≤ 1`. -/
def VacuumNorm : Prop :=
  ∀ D : Setup, (∀ i, 0 ≤ D.V i) →
    (∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p ≤ 1) →
    normSq (bu D) = ∑ G ∈ Finset.univ.filter (IsG D),
        ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p) ∧
    ∑ G ∈ Finset.univ.filter (IsG D),
        ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p)
      ≤ ∏ i : Fin D.K, (∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p) ^ (D.J + 1) ∧
    ∏ i : Fin D.K, (∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p) ^ (D.J + 1) ≤ 1 ∧
    normSq (bu D) ≤ 1

end Reg
