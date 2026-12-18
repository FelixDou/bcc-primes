import ArcL2Targets

/-!
Decomposition for ArcL2, the paper lines 1062-1066 and 1077-1081.
Statements only. All analytic inputs remain visible hypotheses.
The three Estimate definitions only name closed propositions used by the pieces.
-/

namespace ArcsALPlan

open ArcsMV ArcsAL

/-- The real-cutoff tau-square bound of Headline n41, in a fresh namespace. -/
def Tau2 : Prop :=
  ∀ T : ℝ, 1 ≤ T →
    ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤
      T * (1 + Real.log T) ^ 3

/-- Line 1066. The actual normalized Dirichlet convolution, including its zero coefficients. -/
def CoefBound : Prop :=
  ∀ C x M N : ℝ, 0 ≤ C → 1 ≤ Real.log x → 0 < M → 0 < N →
    ∀ (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
      (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      let a : ℕ → ℂ := fun n => ((M * N : ℝ) : ℂ)⁻¹ *
        ∑ m ∈ n.divisors,
          if s0 ∣ m ∧ Nat.Coprime (m / s0) q then
            α (m : ℤ) * χm (m / s0 : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
          else 0
      (∀ t : ℝ, Mal M q s0 χm α t * Nbe N q χk β t = dpoly ⌊4 * (M * N)⌋₊ a t) ∧
      ∀ n : ℕ, ‖a n‖ ≤
        if s0 ∣ n then Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N)
        else 0

/-- Lines 1062-1066. Summing the coefficient squares, then applying MV. -/
def MvMajFromCoef : Prop := CoefBound → Tau2 → MV → MvMajBody

/-- Lines 821-826, used at line 1077: admissibility supplies both hypotheses needed by MvMajBody. -/
def AdmBounds : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), 0 < M → Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)

/-- Lines 1078-1081. Uniform pointwise bound for the full range M ≤ 2x; no lower bound on M is needed. -/
def MalPointEstimate : Prop :=
  ∀ Bq A κ : ℝ, 0 < Bq → 0 < A → 0 < κ → κ < 1 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (M t : ℝ) (q s0 : ℕ) (χm : DirichletCharacter ℂ q) (α : ℤ → ℂ),
        0 < M → M ≤ 2 * x →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) → Adm x κ M α → |t| ≤ x ^ (2 : ℝ) →
        ‖Mal M q s0 χm α t‖ ≤ K * Real.log x ^ (1 - A) / (s0 : ℝ)

/-- Lines 1078-1081. MellinBody is the sole analytic input. -/
def MalPoint : Prop := ArcsMS.MellinBody → MalPointEstimate

/-- Line 1077. The restricted integral on the small-value part of the complete t-band. -/
def SmallPartEstimate : Prop :=
  ∀ As Bt C cX : ℝ, 0 < As → 0 < Bt → 0 ≤ C → 0 < cX →
    ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
        (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ),
        1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
        (∀ m : ℤ, ‖α m‖ ≤ 1) →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
        (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            if ‖Ps P Pset w (t + u)‖ ≤ Real.log x ^ (-As) then
              ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
            else 0) ≤ K * Real.log x ^ (-2 * As + 2 * C + 4 + Bt) / (s0 : ℝ)

/-- Line 1077. The small-value bound from the mean value majorant. -/
def SmallPart : Prop := MvMajBody → SmallPartEstimate

/-- Line 1081. The restricted integral on the complementary, sparse part of the t-band. -/
def SparsePartEstimate : Prop :=
  ∀ cz Cz x1 : ℝ, 0 < cz → ArcsZS.ZAt (1 / 6) 2 cz Cz x1 →
    ∀ As A Bq Bt C κ ϑ cX : ℝ,
      0 < As → 0 < A → 0 < Bq → 0 < Bt → 0 ≤ C → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 → 0 < cX →
      ∀ Cflat : ℝ, 1 ≤ Cflat → 6 * (2 * As + 2) / cz ≤ Cflat →
        ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
          ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
            (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ),
            1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
            1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
            x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
            Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
            (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
            (∀ p : ℕ, ‖w p‖ ≤ 1) → Adm x κ M α →
            (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
            (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
            (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
                if Real.log x ^ (-As) < ‖Ps P Pset w (t + u)‖ then
                  ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
                else 0) ≤ K * Real.log x ^ (3 - 2 * A + 2 * C) / (s0 : ℝ) ^ 2

/-- Line 1081. The sparse estimate from exactly the named inputs used in the paper. -/
def SparsePart : Prop := ArcsZS.S2Body → MalPointEstimate → SparsePartEstimate

/-- Lines 1077-1081. The small-value and strict large-value pieces partition the band, including equality. -/
def BandSplit : Prop :=
  ∀ (R h M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
    (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ), 0 ≤ R →
    (∫ t in (-R)..R,
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) =
      (∫ t in (-R)..R, if ‖Ps P Pset w (t + u)‖ ≤ h then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0) +
      (∫ t in (-R)..R, if h < ‖Ps P Pset w (t + u)‖ then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0)

/-- Lines 1077-1081. Choose As and A, obtain cz before Cflat0, combine both pieces, weaken s0^-2 to s0^-1. -/
def ArcL2FromParts : Prop :=
  AdmBounds → SmallPartEstimate → SparsePartEstimate → BandSplit → ArcsZS.ZBody → ArcL2Body

end ArcsALPlan
