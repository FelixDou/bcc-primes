import Mathlib

/-!
# The precise transfer estimate used in the accompanying paper

This statement is formulated using only Mathlib definitions. A tuple consists
of one prime from each of K selected intervals, in increasing interval order.
The mask enforces 3 modulo 4 on every chosen prime. The cofactor h can carry
any real weight in [-1,1], even one depending on the selected intervals.
-/

namespace BCC.Transfer
open Finset
open scoped Classical

noncomputable def band (c v : ℝ) : Finset ℕ :=
  (range (⌊Real.exp (c*v)⌋₊+1)).filter fun p => p.Prime ∧ Real.exp v < (p:ℝ)

noncomputable def model (w : ℝ) (n : ℕ) : ℝ :=
  (∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ)-1)) *
    (if ∀ p ∈ n.primeFactors, w < (p : ℝ) then 1 else 0)

noncomputable def inner {K : ℕ} (c : ℝ) (v : Fin K → ℝ) (x w : ℝ) (h : ℕ) : ℝ :=
  ∑ a : (i : Fin K) → {p : ℕ // p ∈ band c (v i)},
    let n := ((((∏ i, (a i).val) * h : ℕ) : ℤ) - 2)
    if (∀ i, (a i).val % 4 = 3) ∧ x < (n : ℝ) ∧ (n : ℝ) ≤ 2*x
    then ArithmeticFunction.vonMangoldt n.toNat - model w n.toNat else 0

def Estimate : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, ∀ c κ θ : ℝ, 2 ≤ c → 0 < θ → θ < 1/2 →
    0 < κ → κ < θ → κ < (1-2*θ)/3 → ∃ K : ℕ, 1 ≤ K ∧ ∃ C x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ t : Fin K → ℕ, StrictMono t →
    let v := fun i => Real.log x ^ κ * (8*c)^(t i)
    (∀ i, c * v i ≤ Real.log x ^ θ) →
    ∀ w : ℝ, Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1-κ)) →
    ∀ γ : ℕ → ℝ, (∀ h, |γ h| ≤ 1) →
      |∑ h ∈ Icc 1 (⌊2*x⌋₊+2), γ h * inner c v x w h| ≤ C*x*Real.log x ^ (-A)

end BCC.Transfer
