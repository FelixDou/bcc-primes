import MajFoldDefs
import MajFoldPins

/-!
Statements only. the paper lines 889-892 and 1041-1081.
All declarations below have codomain Prop. The local function G is the finite
sum of QMaj with cmpNu replaced by its integrand, with the same integer ranges.
There are no proofs, no old-chain imports, and no use of UniformFit.
The definition of the q-supported part is imported from MajFoldPins.
-/

namespace ArcsFold.ArcsMJ

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory

/-- Line 1041, step (2): exact real parametrization, including the signed phase. -/
def ArcParam : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), 1 ≤ L → 0 ≤ A0 → 0 < Y → ν ≠ 0 →
    ∀ θ ∈ M1nu L A0 Y ν,
      ∃ (kk : ℕ) (h n : ℤ) (q : ℕ) (h' : ℤ) (lam : ℝ),
        1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
        |-(ν : ℝ) * θ - (h : ℝ) / kk - n| ≤ 2 * L ^ A0 / Y ∧
        q = ν.natAbs * kk ∧ 1 ≤ q ∧ (q : ℝ) ≤ |(ν : ℝ)| * L ^ A0 ∧
        θ = (h' : ℝ) / q + lam / Y ∧
        |lam| ≤ 2 * L ^ A0 / |(ν : ℝ)| ∧ |lam| ≤ 2 * L ^ A0 ∧
        |(ν : ℝ) * lam| ≤ 2 * L ^ A0 ∧
        ∀ (t a b : ℤ),
          Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
            Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν * (a - b)) / q : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ))

/-- Lines 889-892, step (1): integral identity and the supremum bound.
No smoothness is needed here: all appearances of the cutoffs are finite constants. -/
def QMajIntegral : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
  let G : ℝ → ℂ := fun θ =>
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
      ∑ a : Tup X, ∑ b : Tup X,
        sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
          ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                  ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))
  MeasurableSet (M1nu L A0 k.Y ν) ∧ volume (M1nu L A0 k.Y ν) < ⊤ ∧ Continuous G ∧
    IntegrableOn G (M1nu L A0 k.Y ν) ∧
    BddAbove ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) ∧
    QMaj X k L A0 ν M N ξ α β = ∫ θ in M1nu L A0 k.Y ν, G θ ∧
    ‖QMaj X k L A0 ν M N ξ α β‖ ≤
      volume.real (M1nu L A0 k.Y ν) * sSup ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) ∧
    ∀ B : ℝ, 0 ≤ B → (∀ θ ∈ M1nu L A0 k.Y ν, ‖G θ‖ ≤ B) →
      ‖QMaj X k L A0 ν M N ξ α β‖ ≤ volume.real (M1nu L A0 k.Y ν) * B

/-- Line 1041: the unique q-supported part of a positive integer, with all finite
partial sums bounded by the Euler product, then 4^omega(q), then q^2. -/
def S0Split : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    (∀ m : ℕ, 1 ≤ m →
      let s0 := ArcsFold.ArcsMJ.s0Part q m
      1 ≤ s0 ∧ s0 ∣ m ∧ (∀ p ∈ s0.primeFactors, p ∣ q) ∧
        Nat.Coprime (m / s0) q ∧ 1 ≤ m / s0 ∧ s0 * (m / s0) = m ∧
        ∀ d : ℕ, 1 ≤ d → d ∣ m → (∀ p ∈ d.primeFactors, p ∣ q) →
          Nat.Coprime (m / d) q → d = s0) ∧
    Summable (fun d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} =>
      (Real.sqrt (d.val : ℝ))⁻¹) ∧
    (∑' d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q},
      (Real.sqrt (d.val : ℝ))⁻¹) =
        (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ∧
    (∀ B : ℕ,
      (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
        (Real.sqrt (d : ℝ))⁻¹) ≤
          ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ∧
    (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ≤
      (4 : ℝ) ^ q.primeFactors.card ∧
    (4 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) ^ (2 : ℕ)

/-- Line 1041: six unit groups. The boundedness of f is essential for |c| <= 1.
Coordinates 0,1,2,3,4,5 are a,b,m_1,k,r_1,s. No coprimality is imposed on m itself. -/
def CharExpand : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ f : (Fin 6 → (ZMod q)ˣ) → ℂ,
    (∀ u, ‖f u‖ ≤ 1) →
    ∃ (S : Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      S.card ≤ q ^ (6 : ℕ) ∧ (∀ χ ∈ S, ‖c χ‖ ≤ 1) ∧
      ∀ u : Fin 6 → (ZMod q)ˣ,
        f u = ∑ χ ∈ S, c χ * ∏ i : Fin 6, χ i (u i : ZMod q)

/-- Lines 1054-1057: the two prime twists, applied only to squarefree tuple products. -/
def SigChar : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (n : ℕ), Squarefree n →
    sig (fun p => ξ p * χ (p : ZMod q)) n = sig ξ n * χ (n : ZMod q) ∧
    sig (fun p => (starRingEnd ℂ) (ξ p) * χ (p : ZMod q)) n =
      (starRingEnd ℂ) (sig ξ n) * χ (n : ZMod q)

/-- Lines 1055-1057: Adm's actual support and its conjugation invariance.
Port of ArcL2, ArcL2Pins.AdmConj/AdmSize, over the ArcsFold definitions. -/
def AdmConj : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), 0 < M → Adm x κ M α →
    Adm x κ M (fun m => (starRingEnd ℂ) (α m))

/-- Line 1043: support and size consequences of the actual Adm definition. -/
def AdmSupport : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)

/-- Lines 1043-1066, step (4): fixed q,s_0,s_0' and a product of six characters.
The inversion witness is the one supplied by ArcIntFit. All integrability needed
for this identity and the finite-sum/Fubini exchanges is also in the conclusion.
The integral coordinates are (s,t). The rational phase has already been expanded. -/
def KernelSum : Prop :=
  ∀ (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χa χb χm χk χr χs : DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ),
    0 < Y → 0 < M → 0 < N → ν ≠ 0 → 1 ≤ q →
    1 ≤ d → (∀ p ∈ d.primeFactors, p ∣ q) →
    1 ≤ d' → (∀ p ∈ d'.primeFactors, p ∣ q) →
    (∀ i : Fin X.K, 0 < Vb X i) →
    (∀ a : Tup X, Squarefree (aval a)) →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
    Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) →
    (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
        ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
          F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
            (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) →
    let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
      Qp X Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
        M N q d χm χk α β t *
      Qp X Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
        M N q d' χr χs (fun m => (starRingEnd ℂ) (α m))
          (fun n => (starRingEnd ℂ) (β n)) (s - t) *
      ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
    (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      let J : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
        (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)
      Integrable (fun p : ℝ × ℝ => J p.1 p.2) ∧
        (∀ᵐ s : ℝ, Integrable (J s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, J s t)) ∧
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
    (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
    (∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        χa (aval a : ZMod q) * χb (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                χm ((m.toNat / d : ℕ) : ZMod q) * χk (kk : ZMod q) *
                χr ((r.toNat / d' : ℕ) : ZMod q) * χs (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ) ^ (2 : ℕ) *
        ((Y * M * N : ℝ) : ℂ) ^ (2 : ℕ) * ((M * N : ℝ) : ℂ)⁻¹ *
          ∫ s : ℝ, ∫ t : ℝ, H s t

/-- Lines 1041-1081, pointwise conclusion, already summed over q-supported parts
and characters. The exponent is -E-3*A0, so ArcMeas supplies the remaining factor.
Cflat0 is before nu. The positive pointwise constant Cp and x0 are after nu. -/
def ArcPointBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E →
    0 < cY → 0 < cθ → 0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, A0 + 2 ≤ Cflat0 ∧
      ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ Cp x0 : ℝ, 0 < Cp ∧ Real.exp 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ)
            (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
            RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
            (∀ i : Fin X.K, v0 ≤ Vb X i) →
            x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
            (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
              ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
            (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
            let G : ℝ → ℂ := fun θ =>
                ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
                  ∑ a : Tup X, ∑ b : Tup X,
                    sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
                      ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
                      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                          let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
                          α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                            (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) *
                            Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                              ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))
            ∀ θ0 ∈ M1nu (Real.log x) A0 k.Y ν,
              ‖G θ0‖ ≤ Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))

/-- Lines 1041-1081: algebraic reduction plus the two supplied analytic inputs.
In its proof use A = E + 13*A0 + 10 and Bq = Bd = A0+1 in ArcIntBody FIRST.
After nu is fixed, apply ArcIntFit to psi0(u) = psi(-u/nu), Bd and that j.
UniformFit is neither an input nor an imported declaration. -/
def ArcPoint : Prop :=
  ArcParam → S0Split → CharExpand → SigChar → AdmConj → AdmSupport → KernelSum →
    ArcIntFit → ArcIntBody → ArcPointBody

/-- Lines 889-892, 1081: integrate the pointwise bound and apply ArcMeas.
Choose Ch = 4*Cp, after nu; keep the Cflat0 of ArcPointBody, before nu. -/
def MajAssembly : Prop := QMajIntegral → ArcPointBody → ArcMeas → MajBody

/-- Line 889 (M_nu), line 1041: positive Lebesgue measure, not merely membership of 0. -/
def ArcsNonEmpty : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), 1 ≤ L → 0 ≤ A0 → 0 < Y → ν ≠ 0 →
    0 < volume.real (M1nu L A0 Y ν)

end ArcsFold.ArcsMJ
