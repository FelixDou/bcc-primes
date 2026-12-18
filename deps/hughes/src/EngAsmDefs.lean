import HeadTargets
import ArcL2Defs

/-!
# Frozen definitions for Engine (the paper lines 829-835 and 881-883; sec:amp, lines 208-216)

Imports the frozen `HeadTargets` (Headline) and `ArcL2Defs` (ArcL2) by name. Only
definitions; no proofs. `M`, `N` are the paper's `M`, `N'`; `ξ : ℕ → ℂ` is given on primes and
`ξ(a) = sig ξ (aval a)`; `L = log x`; `Z = exp(L^{1-κ})`.

* `EngSum` : the left side of Theorem thm:engine (line 833),
 `∑_h γ(h) ∑_{a ∈ A_T} ξ(a) ∑_{mk+ν=ah} α_m β_k`, with `1 ≤ m ≤ 2M`, `1 ≤ k ≤ 2N`. The sum over `h` is
 over all integers: a pair `(m, k)` contributes `γ((mk+ν)/a)` when `a ∣ mk+ν`.
* `EngineBody` : Theorem thm:engine. The `K_0` bands of `T`, relabelled `1..K_0` (line 837), are the bands of
 `X`: band `i` is the primes of `(e^{w_i}, e^{c w_i}]`, with `w_{i+1} ≥ 8c w_i` (U5),
 `C_♭ log L ≤ w_i` and `c w_i ≤ L^ϑ`. `K_0` is chosen first, then `C_♭0`; the statement is for every
 `C_♭ ≥ C_♭0`; `ν` comes after; `Ch` and `x0` after `ν`.
* `MajBodyIn` : the exact text of the audited bound for `Q_Y^{ξ,maj}` (MajArcs, `MajBody` over the
 original names).
* `VIn` : `V_i ≍_c 1` on the paper's bands (U1), the audited V1 and V3 of Mertens.
* `EngAsm` : the target. The top-level audit discharges the three hypotheses with the audited proofs.
-/

namespace EngineAsm

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex

open Classical in
/-- The left side of Theorem thm:engine (line 833). -/
noncomputable def EngSum (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0

/-- Theorem thm:engine (lines 829-835). -/
def EngineBody : Prop :=
  ∀ (c κ θ C D cX : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ C → 0 < D → 0 < cX →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
          (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
          (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
          (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
          (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
          x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
          (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
          Adm x κ M α →
          (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
          (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
          ‖EngSum X ν M N γ ξ α β‖ ≤ Ch * x * Real.log x ^ (-D)

/-- The exact text of the audited bound for `Q_Y^{ξ,maj}` (line 1081). -/
def MajBodyIn : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E → 0 < cY → 0 < cθ →
    0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 → ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E)

/-- (U1): on the paper's bands `V_i ≍_c 1`, for `w_i` large. -/
def VIn : Prop :=
  ∀ c : ℝ, 2 ≤ c → ∃ v0 v1 W0 : ℝ, 0 < v0 ∧ ∀ (X : Data) (i : Fin X.K),
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) →
    W0 ≤ X.w i → v0 ≤ Vb X i ∧ Vb X i ≤ v1

/-- The target: Theorem thm:engine from the bound for `Q - Q^maj` (HBody), the bound for `Q^maj` and (U1). -/
def EngAsm : Prop := EngineHead.HBody → MajBodyIn → VIn → EngineBody

end EngineAsm
