import DirtyDefs

/-!
# Frozen definitions for TypeI (the paper, sec:typeI, lines 511-549; (eq:bilinear), lines 235-238)

Imports the frozen `DirtyDefs` (Dirty) by name, for `Dirty.Data`, `Dirty.P` (the primes of a band) and
`Dirty.Vb` (`V_i = ∑_{p ∈ P_i} 1/p`). Only definitions; no proofs.

The `K_0` bands of `T`, relabelled `1..K_0` (line 837), are the bands of `X`, as in the frozen statement of
Theorem thm:engine. `A_T` is the set of products of one prime from each band: a tuple is an element of
`(i : Fin X.K) → {p // p ∈ P X i}` (this is `EngineEnd.Tup X`, and `av` is `EngineEnd.aval`, by `rfl`).
`L = log x`, `Q = ⌊x^{9/20}⌋` (line 214), `f` is the paper's `𝔣` (every band prime exceeds it), and the
interval `I ⊂ [1, 4𝔞x]` (line 517) is the set of integers `lo ≤ N ≤ hi` with `1 ≤ lo`, `hi ≤ cA·x`.

* `Fb` : the bilinear form (eq:bilinear), `𝔉(N) = ∑_{ah = N, a ∈ A_T} ξ(a) γ(h)`, for arbitrary `ξ`, `γ`
 (line 513: "not necessarily multiplicative").
* `Bands` : what sec:typeI uses of the bands: they are pairwise disjoint sets of primes, each prime `p` has
 `f < p ≤ exp(L^ϑ)` with `1 ≤ f`.
* `ApBody` : (eq:ap), lines 514-517. The paper has `y ≤ Q`; the hypothesis that no band prime divides `ν` is
 the paper's standing assumption `𝔣 > 𝔞|ν|` (line 239).
* `LsBody` : Lemma lem:ls, lines 519-524.
* `Vr` : `V_r(N) = ∑_{y : r ∣ y, (y, N) = 1} W_y / φ(y)` (line 540); `W` is supported on `y ≤ Q`.
* `TypeIBody` : Lemma lem:typeI, lines 535-541. `tau k` is the `k`-fold divisor function `τ_k`, the paper's
 `τ_C`, and the weight is `|W_y| ≤ τ_k(y) L^k`. The exponent `C2` is chosen after `k` and before `K_0`.
-/

namespace TypeI

open Dirty Finset

/-- `a = ∏_i a_i` for a tuple `a` (one prime from each band). -/
def av {X : Data} (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) : ℕ := ∏ i, (a i).1

/-- The bilinear form (eq:bilinear): `𝔉(N) = ∑_{a ∈ A_T, a ∣ N} ξ(a) γ(N/a)`. -/
noncomputable def Fb (X : Data) (ξ γ : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, if av a ∣ N then ξ (av a) * γ (N / av a) else 0

/-- The bands: pairwise disjoint, and `f < p ≤ exp(L^ϑ)` for every band prime, `1 ≤ f`. -/
def Bands (X : Data) (x θ f : ℝ) : Prop :=
  1 ≤ f ∧ (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) ∧
    ∀ i : Fin X.K, ∀ p ∈ P X i, f < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)

/-- The `k`-fold divisor function `τ_k`. -/
def tau (k n : ℕ) : ℕ := (ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n

/-- (eq:ap), lines 514-517: `∑_{N ≤ 4𝔞x, N ≡ ν (y)} |𝔉(N)| ≪_{K_0} x/y` for `y ≤ Q`. -/
def ApBody : Prop :=
  ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0) (f : ℝ) (ξ γ : ℕ → ℂ) (y : ℕ),
      Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
      (∀ i : Fin X.K, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) →
      (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ y → (y : ℝ) ≤ x ^ (9 / 20 : ℝ) →
      ∑ N ∈ (Icc 1 ⌊cA * x⌋₊).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), ‖Fb X ξ γ N‖ ≤ C * x / y

/-- Lemma lem:ls, lines 519-524: for `R ≥ 1`,
`∑_{y ≤ Q} φ(y)^{-1} ∑_{χ mod y, cond χ ∈ (R, 2R]} |∑_{N ∈ I} 𝔉(N) χ(N)| ≪ x L^3 (R^{-1} + 𝔣^{-1/2})`.
The modulus is `y = j + 1`, `j < Q`. -/
def LsBody : Prop :=
  ∀ (K0 : ℕ) (θ cA : ℝ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0) (f R : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
      Bands X x θ f → 1 ≤ R → (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ lo → (hi : ℝ) ≤ cA * x →
      ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (1 / ((j + 1).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
          ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ ≤
        C * x * Real.log x ^ (3 : ℝ) * (R⁻¹ + f ^ (-(1 / 2 : ℝ)))

/-- `V_r(N) = ∑_{y ≤ Q, r ∣ y, (y, N) = 1} W_y / φ(y)` (line 540). -/
noncomputable def Vr (Q : ℕ) (W : ℕ → ℂ) (r N : ℕ) : ℂ :=
  ∑ y ∈ (Icc 1 Q).filter (fun y : ℕ => r ∣ y ∧ Nat.Coprime y N), W y / ((y.totient : ℝ) : ℂ)

/-- The left side of Lemma lem:typeI: `∑_{y ≤ Q} W_y ∑_{N ∈ I, N ≡ ν (y)} 𝔉(N)`. -/
noncomputable def TLeft (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 Q, W y *
    ∑ N ∈ (Icc lo hi).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), Fb X ξ γ N

open Classical in
/-- The main term of Lemma lem:typeI:
`∑_{r ≤ R_0} ∑*_{ψ mod r} ψ̄(ν) ∑_{N ∈ I} 𝔉(N) ψ(N) V_r(N)`. The modulus is `r = j + 1`, `j < ⌊R_0⌋`. -/
noncomputable def TMain (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi : ℕ) (R0 : ℝ) : ℂ :=
  ∑ j ∈ range ⌊R0⌋₊,
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
        ∑ N ∈ Icc lo hi, Fb X ξ γ N * ψ (N : ZMod (j + 1)) * Vr Q W (j + 1) N

/-- Lemma lem:typeI, lines 535-541. -/
def TypeIBody : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C2 : ℝ,
    ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA → ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (f R0 : ℝ) (ξ γ W : ℕ → ℂ) (lo hi : ℕ),
          Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
          1 ≤ R0 → R0 ≤ f ^ (1 / 10 : ℝ) →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ lo → (hi : ℝ) ≤ cA * x →
          (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) →
          (∀ y : ℕ, ‖W y‖ ≤ (tau k y : ℝ) * Real.log x ^ (k : ℝ)) →
          ‖TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ W ν ξ γ lo hi -
              TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ W ν ξ γ lo hi R0‖ ≤
            C * x * Real.log x ^ C2 * R0 ^ (-(1 / 3 : ℝ))

end TypeI
