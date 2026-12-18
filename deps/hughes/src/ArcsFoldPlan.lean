import ArcsFoldTargets

/-!
Statements only for the analytic major-arc reductions, the paper lines 1043-1075.
Every exported declaration is a closed Prop. No target or intermediate is proved here.
Local lets specify the actual functions, sets and normalizations being asserted.
-/

namespace ArcsFold.ArcsMJ

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV Complex MeasureTheory

/-- Line 1071: angular-frequency Mellin inversion, with the constant before mu. -/
def GHat : Prop :=
  ∀ η0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ μ : ℝ,
      let g : ℝ → ℂ := fun y => (y * η0 y : ℝ) *
        Complex.exp (2 * Real.pi * I * ((μ * y : ℝ) : ℂ))
      ∃ gh : ℝ → ℂ,
        (∀ u : ℝ,
          Integrable (fun v : ℝ => g (Real.exp v) * Complex.exp (-I * (u : ℂ) * (v : ℂ))) ∧
          gh u = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ v : ℝ, g (Real.exp v) * Complex.exp (-I * (u : ℂ) * (v : ℂ))) ∧
        Integrable gh ∧
        (∫ u : ℝ, ‖gh u‖) ≤ Cg * (1 + |μ|) ^ (2 : ℕ) ∧
        ∀ y : ℝ, 0 < y →
          Integrable (fun u : ℝ => gh u * (y : ℂ) ^ ((u : ℂ) * I)) ∧
          g y = ∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)

/-- Line 1073: factorization for any integrable inversion witness supplied by GHat. -/
def BlFactor : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    2 ≤ c → 0 ≤ Cflat → 1 ≤ L →
    BHyp K0 hK0 c κ Cflat cY L X hX k →
    ∀ (η0 : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (gh : ℝ → ℂ),
      (∀ p : ℕ, ‖ρ p‖ ≤ 1) → Integrable gh →
      (∀ y : ℝ, 0 < y →
        Integrable (fun u : ℝ => gh u * (y : ℂ) ^ ((u : ℂ) * I)) ∧
        (y * η0 y : ℝ) * Complex.exp (2 * Real.pi * I * ((μ * y : ℝ) : ℂ)) =
          ∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)) →
      let S : Fin X.K → ℝ → ℂ := fun i τ =>
        ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ ArcsFold.Dirty.P X i,
          ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)
      (∀ (i : Fin X.K) (τ : ℝ), ‖S i τ‖ ≤ 1) ∧
      ∀ t : ℝ,
        Integrable (fun u : ℝ => gh u * (k.Y : ℂ) ^ (-((u : ℂ) * I)) *
          ∏ i : Fin X.K, S i (t + u)) ∧
        Bl X k.Y η0 μ ρ t =
          ∫ u : ℝ, gh u * (k.Y : ℂ) ^ (-((u : ℂ) * I)) *
            ∏ i : Fin X.K, S i (t + u)

/-- Line 1066, (U4): also covers zero bands and zero bands count. -/
def BlSup : Prop :=
  ∀ η0 : ℝ → ℝ, Continuous η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ∀ (X : Data) (Y μ : ℝ) (ρ : ℕ → ℂ),
      0 < Y → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
      ∀ t : ℝ, ‖Bl X Y η0 μ ρ t‖ ≤ 4 * sSup (Set.range (fun y : ℝ => |η0 y|))

/-- Line 1075: any band's dyadic pieces, including all P/Pset/w requirements of ArcL2Body. -/
def Pieces : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L θ : ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    2 ≤ c → 1 ≤ Cflat → Real.exp 1 ≤ L →
    BHyp K0 hK0 c κ Cflat cY L X hX k →
    (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) →
    ∀ (ρ : ℕ → ℂ), (∀ p : ℕ, ‖ρ p‖ ≤ 1) → ∀ i : Fin X.K,
      let Pval : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp (X.w i)
      let Pset : ℕ → Finset ℕ := fun n => (ArcsFold.Dirty.P X i).filter
        (fun p : ℕ => Pval n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Pval n)
      let weight : ℕ → ℕ → ℂ := fun n p =>
        if Pval n ≤ (p : ℝ) then ρ p * (Pval n : ℂ) / (p : ℂ) else 0
      ∃ Iset : Finset ℕ,
        (Iset.card : ℝ) ≤ 2 * L ^ θ ∧
        ArcsFold.Dirty.P X i = Iset.biUnion Pset ∧
        (∀ n ∈ Iset, ∀ m ∈ Iset, n ≠ m → Disjoint (Pset n) (Pset m)) ∧
        (∀ n ∈ Iset,
          0 < Pval n ∧ L ^ Cflat ≤ 2 * Pval n ∧
          Real.log (Pval n) ≤ c * X.w i ∧ Real.log (Pval n) ≤ L ^ θ ∧
          (∀ p ∈ Pset n, p.Prime ∧ Pval n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Pval n) ∧
          (∀ p : ℕ, ‖weight n p‖ ≤ 1) ∧
          (∀ p ∈ Pset n, weight n p = ρ p * (Pval n : ℂ) / (p : ℂ))) ∧
        ∀ τ : ℝ,
          (∑ p ∈ ArcsFold.Dirty.P X i, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)) =
            ∑ n ∈ Iset, ArcsFold.ArcsMV.Ps (Pval n) (Pset n) (weight n) τ

/-- Line 1047: a uniform compact rectangle and mixed derivatives before oscillatory parameters. -/
def KDeriv : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 →
    ∃ (φ0 : ℝ → ℝ) (X0 R : ℝ) (D : ℕ → ℕ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ0 ∧ HasCompactSupport φ0 ∧
      (∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ0 y = 0) ∧
      (∀ y : ℝ, 1 ≤ y → y ≤ 16 → φ0 y = 1) ∧
      1 ≤ X0 ∧ 0 < R ∧ (∀ j1 j2 : ℕ, 0 < D j1 j2) ∧
      ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
        let K : ℝ → ℝ → ℂ := fun z ζ =>
          (φ0 (Real.exp z) * φ0 (Real.exp (z + ζ / X)) : ℝ) *
          (ψ0 (X * Real.exp z * (Real.exp (ζ / X) - 1)) : ℝ) *
          Complex.exp (2 * Real.pi * I *
            ((lam * (X * Real.exp z * (Real.exp (ζ / X) - 1)) : ℝ) : ℂ))
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K) ∧
        HasCompactSupport (Function.uncurry K) ∧
        tsupport (Function.uncurry K) ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R ∧
        ∀ (j1 j2 : ℕ) (z ζ : ℝ),
          ‖iteratedDeriv j1 (fun z' : ℝ =>
              iteratedDeriv j2 (fun ζ' : ℝ => K z' ζ') ζ) z‖ ≤
            D j1 j2 * Λ ^ (j1 + j2)

/-- Lines 1049-1051 and 1066: fit at Lambda=(log x)^Bd, for every j, hence the supplied j. -/
def ArcIntFit : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 →
    ∀ Bd : ℝ, 0 < Bd → ∀ j : ℕ,
      ∃ CF x0 : ℝ, 0 < CF ∧ ∀ x M N lam : ℝ, x0 ≤ x →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → |lam| ≤ Real.log x ^ Bd →
        1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤
            CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) *
              (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ0 ((M * N) * (w - w')) : ℝ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)

/-- Line 1066: full and tail integrability, and the tail saving; j is chosen before Cflat. -/
def ArcIntTail : Prop :=
  BlSup → MvMajBody →
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∀ j : ℕ, 4 < (j : ℝ) → A + 2 * Bd + 2 * C + 4 < (j : ℝ) / 2 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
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
        let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
          Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
          Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
          ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
        let Rcut : ℝ := Real.log x ^ (Bd + 1)
        Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
        Integrable (fun p : ℝ × ℝ =>
          if Rcut < |p.1| ∨ M * N * Rcut < |p.2| then H p.1 p.2 else 0) ∧
        ‖∫ s : ℝ, ∫ t : ℝ,
          if Rcut < |s| ∨ M * N * Rcut < |t| then H s t else 0‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- Line 1066: the central rectangle; valid for every natural j before Cflat. -/
def ArcIntMain : Prop :=
  ArcL2BBody →
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∀ j : ℕ,
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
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
        let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
          Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
          Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
          ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
        let Rcut : ℝ := Real.log x ^ (Bd + 1)
        Integrable (fun p : ℝ × ℝ =>
          if |p.1| ≤ Rcut ∧ |p.2| ≤ M * N * Rcut then H p.1 p.2 else 0) ∧
        ‖∫ s : ℝ, ∫ t : ℝ,
          if |s| ≤ Rcut ∧ |t| ≤ M * N * Rcut then H s t else 0‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- Lines 1071-1075: the printed L2 target from the Mellin and dyadic intermediates. -/
def ArcL2BAssembly : Prop := GHat → BlFactor → Pieces → ArcL2B

/-- Lines 1047-1051: compact smooth mixed derivative control implies the kernel target. -/
def KerInvAssembly : Prop := KDeriv → KerInv

/-- Line 1066: splitting the full integrable function into tail and central rectangle. -/
def ArcIntAssembly : Prop := BlSup → ArcIntTail → ArcIntMain → ArcInt

/-- Lines 1049-1051 and 1066: specialization at the common logarithmic scale. -/
def FitAssembly : Prop := KerInv → ArcIntFit

end ArcsFold.ArcsMJ
