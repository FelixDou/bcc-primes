import ArcsFoldDefs

/-!
# Target shapes of ArcRed (the paper lines 1043-1075). Statements only.

* `ArcL2B := ArcL2Body → ArcL2BBody`: (eq:arcL2) as printed, with `B` in place of `P_s` (lines 1071-1075:
 `ĝ`, the prime of band 1, Minkowski), for the generic data of `Bl`. The exponents of `q ≤ L^{Bq}`,
 `|t| ≤ MN·L^{Bt}` and `|μ| ≤ L^{Bm}` are free; the paper's are `A_0 + 1`, `A_0 + 2` and `A_0 + 1`.
* `KerInv`: the Fourier inversion of lines 1043-1051. For `ψ0` smooth of compact support (the paper's
 `ψ_ν`) and every `j`, constants `CF`, `X0` such that for `Λ ≥ 1`, `X ≥ X0`, `|λ| ≤ Λ` there is `F` with
 `|F(v,s)| ≤ CF (1 + |v|/Λ)^{-j} (1 + |s|/Λ)^{-j}` and
 `ψ0(X(w-w')) e(λX(w-w')) = X^{-1} ∬ F(t/X, s) w^{it} (w')^{i(s-t)} dt ds` for `w, w' ∈ [1,16]`.
 `F` may depend on `j`. The integrability of `(s,t) ↦ F(t/X, s)` is part of the conclusion.
* `ArcInt := MvMajBody → ArcL2BBody → ArcIntBody`: the bound for (eq:arcint) (line 1066 and the
 sentences after it), `≤ K·CF·L^{-A}(s_1 s_2)^{-1/2}`, for every continuous `F` with the decay above at the
 scale `L^{Bd}` and the exponent `j` that the statement supplies, and for two independent data sets.
* `NonVacB`: the hypotheses of `ArcL2BBody` hold together, for every `C_♭ ≥ 1` and arbitrarily large `x`, in
 the form in which the downstream module meets them (`RootHyp` at the audited parameters of Headline),
 with the integral positive.
-/

namespace ArcsFold.ArcsMJ

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV Complex

/-- (eq:arcL2) as printed, for the generic `Bl`. -/
def ArcL2BBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bt Bm C Ad cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bt → 0 < Bm → 0 ≤ C → 0 < Ad →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ : ℝ) (q s0 : ℕ)
        (χm χk : DirichletCharacter ℂ q) (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ| ≤ Real.log x ^ Bm → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
        Adm x κ M α →
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Bl X k.Y η0 μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)

/-- ArcL2B: (eq:arcL2) as printed from its reduced form (closed in ArcL2). -/
def ArcL2B : Prop := ArcL2Body → ArcL2BBody

/-- The Fourier inversion of lines 1043-1051. -/
def KerInv : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 → ∀ j : ℕ,
    ∃ CF X0 : ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
      ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
        (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Λ) ^ (-(j : ℝ)) * (1 + |s| / Λ) ^ (-(j : ℝ))) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1) ∧
        ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
          ((ψ0 (X * (w - w')) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((lam * (X * (w - w')) : ℝ) : ℂ)) =
            ((X : ℂ))⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
              F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)

/-- The bound for (eq:arcint), for two independent data sets and every `F` with the decay of `KerInv`. -/
def ArcIntBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ (j : ℕ) (Cflat0 : ℝ), ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
            Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
            Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
            ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
          K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- ArcInt: the bound for (eq:arcint) from (eq:mvmaj) and the printed (eq:arcL2). -/
def ArcInt : Prop := MvMajBody → ArcL2BBody → ArcIntBody

/-- Non-vacuity of `ArcL2BBody`, at the audited parameters of Headline (`K0 = 21`, `c = 2`,
`κ = 1/10`, `θ = 3/10`, `A0 = 2`, `cY = cθ = ηm = 1`), for every `C_♭ ≥ 1` and arbitrarily large `x`, under
`RootHyp` with `k.η = etaNV`, `X.J = ⌊L^κ⌋` and `β` on `Z`-sifted integers (as Headline and the
downstream module require), with `q ≥ 3`, `s0 ≥ 2`, `μ ≠ 0`, `χm` non-principal and the integral positive. -/
def NonVacB : Prop :=
  ∀ Bq Bt Bm C cX Cflat : ℝ, 0 < Bq → 0 < Bt → 0 < Bm → 0 ≤ C → 0 < cX → 1 ≤ Cflat →
    ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (X : Data) (hX : X.K = 21) (k : Kern) (M N μ : ℝ) (q s0 : ℕ)
        (χm χk : DirichletCharacter ℂ q) (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp 21 (by norm_num) 2 (1 / 10) (3 / 10) 2 Cflat 1 1 1 (Real.log x) psiNV X hX k ∧
        k.η = etaNV ∧ X.J = ⌊Real.log x ^ (1 / 10 : ℝ)⌋₊ ∧
        (∀ i : Fin X.K, (1 / 32 : ℝ) ≤ Vb X i) ∧
        3 ≤ q ∧ (q : ℝ) ≤ Real.log x ^ Bq ∧ 2 ≤ s0 ∧ (∀ p ∈ s0.primeFactors, p ∣ q) ∧ χm ≠ 1 ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        μ ≠ 0 ∧ |μ| ≤ Real.log x ^ Bm ∧ (∀ p : ℕ, ‖ρ p‖ ≤ 1) ∧
        Adm x (1 / 10) M α ∧
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - (1 / 10 : ℝ))) → ¬ (p : ℤ) ∣ n) ∧
        (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) ∧
        0 < ∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Bl X k.Y etaNV μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2

end ArcsFold.ArcsMJ
