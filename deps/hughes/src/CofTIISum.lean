import CofTIIDefs

/-!
# CofTIISum: sum-transport pieces of the split of `CofPlan.TypeIITerm`

Imports the frozen `CofTIIDefs` by name. Closed `Prop`s only; no proofs. Names follow n104's table F1.
`U = x^(1/5)`, `T = fa x`, `L = log x`; `gM`, `gq`, `gR`, `Hfa`, `Gam`, `dmask` are in `CofTIIDefs`.
-/

namespace CofTII

open Dirty EngineEnd ArcsAL Finset

open Classical in
/-- L06. For `h > 0`, `Fb(h.toNat)` is the tuple sum with integer divisibility and `Gam γ`. -/
def NatIntFb : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ) (h : ℤ), 0 < h →
    TypeI.Fb X (sig ξ) γ h.toNat =
      ∑ a : Tup X, if ((aval a : ℕ) : ℤ) ∣ h then sig ξ (aval a) * Gam γ (h / ((aval a : ℕ) : ℤ)) else 0

/-- L07. For `h > 0` and unit `ξ`, `γ`: `‖Fb(h.toNat)‖ ≤ WX X h`. -/
def FbMajorant : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ) (h : ℤ), 0 < h →
    (∀ p, ‖ξ p‖ ≤ 1) → (∀ t, ‖γ t‖ ≤ 1) →
    ‖TypeI.Fb X (sig ξ) γ h.toNat‖ ≤ CofPlan.WX X h

/-- L08. A coefficient difference of at most `τ(n)^3/H` moves `Sfa` by at most `∑ τ(n)^3 WX(fa n + ν) / H`. -/
def TailSum : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x H : ℝ) (f g : ℕ → ℂ),
    0 < H → (∀ p, ‖ξ p‖ ≤ 1) → (∀ t, ‖γ t‖ ≤ 1) →
    (∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 0 < (fa : ℤ) * (n : ℤ) + ν) →
    (∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ‖f n - g n‖ ≤ ((n.divisors.card : ℕ) : ℝ) ^ 3 / H) →
    ‖CofPlan.Sfa X ξ γ fa ν x f - CofPlan.Sfa X ξ γ fa ν x g‖ ≤
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        ((n.divisors.card : ℕ) : ℝ) ^ 3 * CofPlan.WX X ((fa : ℤ) * (n : ℤ) + ν)) / H

/-- L09. With `BandShiu` (at `b = fa`, `cY = 1`, `Y = H = x`): a coefficient difference of at most
`τ(n)^3 / L^Cp` moves `Sfa` by at most `C x L^(7 - Cp)`, uniformly in the bands. -/
def BandTail : Prop :=
  CofPlan.BandShiu → Cof.ShiuTau3 →
  ∀ (c θ Cp : ℝ) (K0 fa : ℕ), 2 ≤ c → 0 < θ → θ < 1 → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ f g : ℕ → ℂ),
          CofPlan.BandHyp c θ Cflat x X →
          (∀ p, ‖ξ p‖ ≤ 1) → (∀ t, ‖γ t‖ ≤ 1) →
          (∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ‖f n - g n‖ ≤ ((n.divisors.card : ℕ) : ℝ) ^ 3 / Real.log x ^ Cp) →
          ‖CofPlan.Sfa X ξ γ fa ν x f - CofPlan.Sfa X ξ γ fa ν x g‖ ≤
            C * x * Real.log x ^ (7 - Cp)

/-- L12. Every `y > U > 0` lies in exactly one dyadic interval `(U 2^i, 2 U 2^i]`. -/
def DyadicUnique : Prop :=
  ∀ U y : ℝ, 0 < U → U < y → ∃! i : ℕ, U * (2 : ℝ) ^ i < y ∧ y ≤ 2 * (U * (2 : ℝ) ^ i)

/-- L13. The grid: at most `Hfa^2 L^2` blocks; engine scales on every block; every pair `m, k > U` with
`T < m k ≤ 2T` lies in exactly one block. -/
def GridFacts : Prop :=
  ∀ (x : ℝ) (fa : ℕ), Real.exp 1 ≤ x → 1 ≤ fa →
    ((gR x fa).card : ℝ) ≤ Hfa fa ^ 2 * Real.log x ^ (2 : ℕ) ∧
    (∀ ij ∈ gR x fa, x ^ (1 / 6 : ℝ) ≤ gM x ij.1 ∧ x ^ (1 / 6 : ℝ) ≤ gM x ij.2 ∧
        gM x ij.1 * gM x ij.2 ≤ 2 * (fa : ℝ) * x) ∧
    (∀ m k : ℝ, x ^ (1 / 5 : ℝ) < m → x ^ (1 / 5 : ℝ) < k →
      (fa : ℝ) * x < m * k → m * k ≤ 2 * ((fa : ℝ) * x) →
      ∃! ij : ℕ × ℕ, ij ∈ gR x fa ∧ gM x ij.1 < m ∧ m ≤ 2 * gM x ij.1 ∧
        gM x ij.2 < k ∧ k ≤ 2 * gM x ij.2)

/-- L15. The divisor-pair sum against `Fb(fa n + ν)` is the sum over the blocks of the frozen `HypSum`,
for any `a`, `b` supported above `U` with `fa ∣ m` on the support of `a`. -/
def DyadicHypSum : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (fa : ℕ) (x : ℝ) (a b : ℤ → ℂ),
    Real.exp 1 ≤ x → 1 ≤ fa → 0 ≤ (fa : ℝ) * x + (ν : ℝ) →
    (∀ m : ℤ, a m ≠ 0 → x ^ (1 / 5 : ℝ) < (m : ℝ) ∧ fa ∣ m.toNat) →
    (∀ k : ℤ, b k ≠ 0 → x ^ (1 / 5 : ℝ) < (k : ℝ)) →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (∑ m ∈ (fa * n).divisors, a (m : ℤ) * b ((fa * n / m : ℕ) : ℤ)) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) =
      ∑ ij ∈ gR x fa, CofPlan.HypSum X ν (gM x ij.1) (gM x ij.2) ((fa : ℝ) * x) (Gam γ) ξ
        (dmask (gM x ij.1) a) (dmask (gM x ij.2) b)

end CofTII
