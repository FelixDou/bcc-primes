import Cof2T12

/-!
# Cof2T12K: the corrected weight statement of the split of `Cof2Plan.T12TypeI` (Cofactor2)

Imports the frozen `Cof2T12` (and through it `Cof2Plan`). Fresh namespace `Cof2T12K`. One closed `Prop`; no new
definitions and no proofs. It replaces `Cof2T12.T12Weights` (n97), which is false at `κ = 1` (n100: there
`Z = exp(L^0) = e < 3`, and for `𝔞 = 3`, `ν = 1` one has `W1a(3) = -1` while `(3, 2𝔞|ν|) = 3`, for every `x ≥ 243`).
The only change is the hypothesis `κ < 1`: then `Z = exp(L^{1-κ}) → ∞`, so `Z ≥ 2𝔞|ν|` for large `x`, and the
`R_Z`-rough factors `d`, `ℓ` of `W1a`, `W1`, `W2` are coprime to `2𝔞|ν|`. The range of the parent `T12TypeI`
(`0 < θ`, `2θ + 3κ < 1`) gives `κ < 1/3`.
-/

namespace Cof2T12K

open Cof2Plan Cof2T12

/-- For `0 < κ < 1`: `W1a`, `W1`, `W2` and `Wmod w` (every `L ≤ w ≤ Z`) are `WOK` for large `x`. -/
def T12Weights : Prop :=
  ∀ (κ : ℝ) (fa : ℕ) (ν : ℤ), 0 < κ → κ < 1 → 1 ≤ fa → ν ≠ 0 → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    WOK x fa ν (W1a x κ fa ν) ∧ WOK x fa ν (W1 x κ fa ν) ∧ WOK x fa ν (W2 x κ fa ν) ∧
      ∀ w : ℝ, Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) → WOK x fa ν (Wmod x fa ν w)

end Cof2T12K
