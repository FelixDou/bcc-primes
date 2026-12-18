import ArcsFoldPlan

/-!
# Frozen definitions and targets of MajArcs (the paper lines 889-892 and 1041-1081)

Statements only; no proofs. It imports the frozen `ArcsFoldPlan` (hence `ArcsFoldTargets`,
`ArcsFoldDefs` and the four files below them) and nothing of the older chain.

The four definitions `M1nu`, `cmpNu`, `Hnu`, `QMaj` are copied from the frozen files of earlier stages
(`Engine.M1nu`, `Engine.cmpNu` of EngineDefs; `EngineEnd.Hnu` of EndDefs; `EngineHead.QMaj` of HeadDefs)
under the prefix `ArcsFold.`, exactly as the base declarations of `ArcsFoldDefs` were. Each equals its
original definition by `rfl` (checked in `MajProbe.lean`).

* `M1nu L A0 Y ν` : the paper's `M_ν = {θ ∈ T : -νθ ∈ M_1}` (line 889), inside `[0,1)`.
* `cmpNu L A0 Y ν n` : `∫_{M_ν} e(θ n) dθ`.
* `Hnu k L A0 ν t a b` : `H_ν(t; a, b) = ψ_ν(t/Y) ∫_{M_ν} e(θ(t - ν(a-b))) dθ`, `ψ_ν(u) = ψ_1(-u/ν)` (line 889).
* `QMaj` : `Q_Y^{ξ,maj}` (line 892), over all `a, b ∈ A_T`, `1 ≤ m, r ≤ 2M`, `1 ≤ k, s ≤ 2N`; here `M`, `N` are
 the paper's `M`, `N'`, and `ξ` is given on primes (`ξ(a) = sig ξ a`).
* `ArcMeas` : `|M_ν| ≤ 4 L^{3A_0}/Y`. Closed in Headline; an input here.
* `MajBody` : `Q_Y^{ξ,maj} ≪ Y M N L^{-E}` for every fixed `E` (line 1081, end), under `RootHyp`, with the
 cutoffs `η0`, `ψ` smooth and fixed before the constants, `C_♭0` fixed before `ν`, and `Ch`, `x0` after `ν`.
* `Maj := ArcIntFit → ArcIntBody → ArcMeas → MajBody` : the target.
-/

namespace ArcsFold.Engine

open ArcsFold.Dirty

/-- `M_ν = {θ ∈ T : -νθ ∈ M_1}` (line 889), as a subset of `[0,1)`. -/
def M1nu (L A0 Y : ℝ) (ν : ℤ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ M1 L A0 Y}

/-- `∫_{M_ν} e(θ n) dθ`, Lebesgue measure. -/
noncomputable def cmpNu (L A0 Y : ℝ) (ν n : ℤ) : ℂ :=
  ∫ θ in M1nu L A0 Y ν, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

end ArcsFold.Engine

namespace ArcsFold.EngineEnd

open ArcsFold.Dirty ArcsFold.Engine

/-- `H_ν(t; a, b) = ψ_ν(t/Y) ∫_{M_ν} e(θ(t - ν(a-b))) dθ` (line 889). -/
noncomputable def Hnu (k : Kern) (L A0 : ℝ) (ν t : ℤ) (a b : ℕ) : ℂ :=
  (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) * cmpNu L A0 k.Y ν (t - ν * ((a : ℤ) - b))

end ArcsFold.EngineEnd

namespace ArcsFold.EngineHead

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd

/-- `Q_Y^{ξ,maj}` (line 892), over all `a, b`. -/
noncomputable def QMaj (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
              Hnu k L A0 ν ((aval b : ℤ) * m * kk - (aval a : ℤ) * r * s) (aval a) (aval b)

end ArcsFold.EngineHead

namespace ArcsFold.ArcsMJ

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd
  ArcsFold.EngineHead ArcsFold.ArcsAL Complex

/-- `|M_ν| ≤ 4 L^{3A_0}/Y` (line 1041: `O(|ν| L^{2A_0})` arcs of width `≪ L^{A_0}/Y`). -/
def ArcMeas : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), ν ≠ 0 → 0 ≤ L → 0 ≤ Y →
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu L A0 Y ν) ≤ 4 * L ^ (3 * A0) / Y

/-- The bound for `Q_Y^{ξ,maj}` (line 1081, end). -/
def MajBody : Prop :=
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

/-- The target: the major arcs from the fit of the kernel, the bound for (eq:arcint) and the measure of the
arcs. -/
def Maj : Prop := ArcIntFit → ArcIntBody → ArcMeas → MajBody

end ArcsFold.ArcsMJ
