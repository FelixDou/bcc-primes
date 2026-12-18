import EngAsmDefs

/-!
Statements for the assembly of the paper lines 829-835 and 881-883.
Only Prop definitions. The original 26-file chain is the sole import closure.
All new arithmetic expressions are local lets, not alternate frozen definitions.
-/

namespace EngineAsm.Plan

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open Classical

/-- Line 881, reduction (1): the two fixed smooth cutoffs, with all HBody bounds.
The order is the coerced infinity of NatInfinity, exactly as in HBody/MajBodyIn. -/
def Cutoffs (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ) : Prop :=
  0 < ηm ∧ 0 < ψm ∧ 4 < T0 ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0 ∧
  HasCompactSupport η0 ∧
  (∀ t : ℝ, (t < 1 ∨ 4 < t) → η0 t = 0) ∧
  (∀ t : ℝ, 0 ≤ η0 t ∧ |η0 t| ≤ ηm) ∧
  (∀ (n : ℕ) (t : ℝ), 2 ≤ t → t ≤ (2 : ℝ) ^ n →
    ∑ j ∈ Finset.range n, η0 (t / (2 : ℝ) ^ j) = 1) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
  (∀ t : ℝ, |ψ t| ≤ ψm) ∧
  (∀ t : ℝ, T0 < |t| → ψ t = 0) ∧
  (∀ t : ℝ, |t| ≤ 4 → ψ t = 1)

/-- Line 881, reduction (1): existence, not an assumed cutoff. -/
def PartUnity : Prop :=
  ∃ (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ), Cutoffs η0 ψ ηm ψm T0

/-- Lines 821-826, used at 881 and 1037. Follows the sharp statement of
MajArcs n31 AdmSupport, with the original ArcsAL.Adm. -/
def AdmBasic : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)

/-- Lines 837-845 (U1,U2,U5): precisely the four band premises in EngineBody. -/
def Bands (c Cflat θ x : ℝ) (X : Data) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
  (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

/-- Line 881 and (U2), reduction (2). A concrete finite range and its contributing
subset; RootHyp is on X with only J replaced. Count is a real inequality. -/
def ScaleFit : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat ηm x : ℝ)
    (η0 ψ : ℝ → ℝ) (X : Data) (hX : X.K = K0),
    2 ≤ c → 0 < κ → 0 < θ → 1 ≤ Cflat → 2 ≤ Real.log x →
    (∀ t : ℝ, |η0 t| ≤ ηm) →
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → η0 t = 0) →
    Bands c Cflat θ x X →
    let L := Real.log x
    let X' : Data := { X with J := ⌊L ^ κ⌋₊ }
    let n : ℕ := ⌈(K0 : ℝ) * L ^ θ / Real.log 2⌉₊ + 1
    let scales : Finset ℕ := (Finset.range n).filter
      (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
    (∀ a : Tup X, 2 ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ (2 : ℝ) ^ n) ∧
    (∀ j : ℕ, j ∈ scales ↔ ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0) ∧
    (scales.card : ℝ) ≤ 2 * K0 * L ^ θ + 2 ∧
    (∀ j ∈ scales,
      let k : Kern := ⟨(2 : ℝ) ^ j, 1, η0, ψ, cmpM1 L A0 ((2 : ℝ) ^ j)⟩
      RootHyp K0 hK0 c κ θ A0 Cflat 4 (K0 : ℝ) ηm L ψ X' hX k)

/-- Line 881, the exact finite dyadic split. No positivity assumption on h is
needed here: each block uses the same integer quotient as EngSum. -/
def DyadicSplit : Prop :=
  ∀ (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) (η0 : ℝ → ℝ) (n : ℕ),
    (∀ a : Tup X, 2 ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ (2 : ℝ) ^ n) →
    (∀ t : ℝ, 2 ≤ t → t ≤ (2 : ℝ) ^ n →
      ∑ j ∈ Finset.range n, η0 (t / (2 : ℝ) ^ j) = 1) →
    let scales : Finset ℕ := (Finset.range n).filter
      (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
    let T : ℕ → ℂ := fun j =>
      ∑ a : Tup X, sig ξ (aval a) * (η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
            γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
    EngSum X ν M N γ ξ α β = ∑ j ∈ scales, T j

/-- Lines 881-883, reduction (3). The block and S use exactly EngSum/QXi's
signed integer Icc ranges. Summability and the h-support bound are conclusions.
The explicit positivity premise is discharged from AdmBasic and large x in Assembly. -/
def CauchyStep : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ),
    0 < M → 0 < N → 0 < k.Y → (|ν| : ℝ) ≤ M * N →
    (∀ i : Fin X.K, Vb X i ≠ 0) →
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0) →
    (∀ h : ℤ, ‖γ h‖ ≤ 1) →
    (∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
      ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν) →
    let S : ℤ → ℂ := fun h =>
      ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0
    let T : ℂ :=
      ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
            γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
    (Function.support S).Finite ∧
    (∀ h : ℤ, S h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y) ∧
    Summable (fun h : ℤ => γ h * S h) ∧
    Summable (fun h : {h : ℤ // 0 < h} => ‖S h‖ ^ 2) ∧
    T = ∑' h : ℤ, γ h * S h ∧
    (((∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β ∧
    ‖T‖ ^ 2 ≤ (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) *
      ‖QXi X k ν M N ξ α β‖

/-- Lines 881,1037,1039,1081, reduction (1),(4): combined estimate with explicit
K0 and constant order. E0/A0/K0 conditions are conclusions, not extra assumptions.
v0,v1 and Cflat0 precede Cflat and nu. Ch,x0 follow nu and are uniform in all data.
The upper and lower V bounds needed by the final sum are returned as conclusions. -/
def QEstimate : Prop :=
  ∀ (c κ θ C D cX : ℝ),
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ C → 0 < D → 0 < cX →
    let F : ℝ := 2 * D + 2
    let E0 : ℝ := F + 2 * C + 1
    let A0 : ℝ := E0 + 2
    let K0 : ℕ := max 1 ⌈(2 * E0 + 2) / κ⌉₊
    ∃ hK0 : 1 ≤ K0,
      0 < E0 ∧ 1 ≤ A0 ∧ E0 + 1 < A0 ∧ 2 * E0 + 2 ≤ κ * K0 ∧
      ∀ (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ), Cutoffs η0 ψ ηm ψm T0 →
        ∃ v0 v1 : ℝ, 0 < v0 ∧ 0 < v1 ∧
        ∃ Cflat0 : ℝ, 1 ≤ Cflat0 ∧ 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat0 ∧
        ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
          ∃ Ch x0 : ℝ, 0 ≤ Ch ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ)
              (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
              RootHyp K0 hK0 c κ θ A0 Cflat 4 (K0 : ℝ) ηm (Real.log x) ψ X hX k →
              k.η = η0 → X.J = ⌊Real.log x ^ κ⌋₊ →
              x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
              (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
                ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) →
                  ¬ (p : ℤ) ∣ s) →
              (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
              (∀ i : Fin X.K, v0 ≤ Vb X i ∧ Vb X i ≤ v1) ∧
              ‖QXi X k ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-F)

/-- Lines 881,1037,1039,1081: the two audited halves and U1 imply QEstimate.
Only AdmBasic is an intermediate premise; PartUnity supplies Cutoffs at assembly. -/
def QBound : Prop := AdmBasic → EngineHead.HBody → MajBodyIn → VIn → QEstimate

/-- Lines 829-835,881-883, reduction (5): the finite dyadic sum and Cauchy close
the target from QEstimate. The three analytic inputs enter through QBound. -/
def Assembly : Prop :=
  PartUnity → AdmBasic → ScaleFit → DyadicSplit → CauchyStep → QEstimate → EngineBody

/-- Lines 829-835: non-vacuity at every K0. The conjunction repeats the data
hypotheses of EngineBody verbatim and in the same order, followed by nonzero alpha,beta.
The bounded gamma and xi are witnesses too, rather than omitted premises. -/
def EngLive : Prop :=
  ∀ (K0 : ℕ) (c κ θ C cX Cflat : ℝ),
    1 ≤ K0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
    0 ≤ C → 0 < cX → 1 ≤ Cflat →
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∃ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
        (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
        (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        (∀ h : ℤ, ‖γ h‖ ≤ 1) ∧ (∀ p : ℕ, ‖ξ p‖ ≤ 1) ∧
        Adm x κ M α ∧
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) ∧
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) ∧
        (∃ m : ℤ, α m ≠ 0) ∧ (∃ s : ℤ, β s ≠ 0)

end EngineAsm.Plan
