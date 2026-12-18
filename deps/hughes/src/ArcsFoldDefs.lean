import DirtyDefs

-- Source CountDefs.lean: Count.Vec
namespace ArcsFold.Count
abbrev Vec : Type := ℤ × ℤ

end ArcsFold.Count

-- Source CountDefs.lean: Count.e1
namespace ArcsFold.Count
def e1 : Vec := (1, 0)

end ArcsFold.Count

-- Source CountDefs.lean: Count.det
namespace ArcsFold.Count
def det (z w : Vec) : ℤ := z.1 * w.2 - z.2 * w.1

end ArcsFold.Count

-- Source CountDefs.lean: Count.Primitive
namespace ArcsFold.Count
def Primitive (z : Vec) : Prop := Int.gcd z.1 z.2 = 1

end ArcsFold.Count

-- Source CountDefs.lean: Count.tau
namespace ArcsFold.Count
noncomputable def tau (rho : ℝ) (z : Vec) : ℝ :=
  (z.1 : ℝ) - rho * (z.2 : ℝ)

end ArcsFold.Count

-- Source CountDefs.lean: Count.PositionSet
namespace ArcsFold.Count
abbrev PositionSet := _root_.Count.PositionSet

end ArcsFold.Count

-- Source CountDefs.lean: Count.PositionSet.Pos
namespace ArcsFold.Count
abbrev PositionSet.Pos {rho : ℝ} (P : PositionSet rho) : Type :=
  {z : Vec // z ∈ P.points}

end ArcsFold.Count

-- Source CountDefs.lean: Count.CompanionChoice
namespace ArcsFold.Count
abbrev CompanionChoice {rho : ℝ} (P : PositionSet rho) := _root_.Count.CompanionChoice P

end ArcsFold.Count

-- Source DirtyDefs.lean: Dirty.Data
namespace ArcsFold.Dirty
open ArcsFold.Count
abbrev Data := _root_.Dirty.Data

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.P
namespace ArcsFold.Dirty
open ArcsFold.Count
variable (X : Data)
def P (i : Fin X.K) : Finset ℕ := (X.band i).filter Nat.Prime

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.Vb
namespace ArcsFold.Dirty
open ArcsFold.Count
variable (X : Data)
noncomputable def Vb (i : Fin X.K) : ℝ := ∑ p ∈ P X i, (1 : ℝ) / p

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.Kern
namespace ArcsFold.Dirty
open ArcsFold.Count
abbrev Kern := _root_.Dirty.Kern

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.dZ
namespace ArcsFold.Dirty
open ArcsFold.Count
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.M1
namespace ArcsFold.Dirty
open ArcsFold.Count
def M1 (L A0 Y : ℝ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.cmpM1
namespace ArcsFold.Dirty
open ArcsFold.Count
noncomputable def cmpM1 (L A0 Y : ℝ) (n : ℤ) : ℂ :=
  ∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

end ArcsFold.Dirty

-- Source MvDefs.lean: ArcsMV.dpoly
namespace ArcsFold.ArcsMV
noncomputable def dpoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((t : ℂ) * Complex.I)

end ArcsFold.ArcsMV

-- Source MvDefs.lean: ArcsMV.Ps
namespace ArcsFold.ArcsMV
noncomputable def Ps (P : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)

end ArcsFold.ArcsMV

-- Source ArcL2Defs.lean: ArcsAL.sPart
namespace ArcsFold.ArcsAL
open Complex
noncomputable def sPart (Z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p

end ArcsFold.ArcsAL

-- Source ArcL2Defs.lean: ArcsAL.rPart
namespace ArcsFold.ArcsAL
open Complex
noncomputable def rPart (Z : ℝ) (n : ℕ) : ℕ := n / sPart Z n

end ArcsFold.ArcsAL

-- Source ArcL2Defs.lean: ArcsAL.Adm
namespace ArcsFold.ArcsAL
open Complex
def Adm (x κ M : ℝ) (α : ℤ → ℂ) : Prop :=
  ∃ (v M1 M2 : ℝ) (g0 : ℕ → ℂ), |v| ≤ x ∧ M ≤ M1 ∧ M1 ≤ M2 ∧ M2 ≤ 2 * M ∧ (∀ n : ℕ, ‖g0 n‖ ≤ 1) ∧
    ∀ m : ℤ, α m =
      if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
        (m : ℂ) ^ ((v : ℂ) * I) * g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) *
          ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ) *
          (if x ^ (1 / 5 : ℝ) < (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℝ) then 1 else 0)
      else 0

end ArcsFold.ArcsAL

-- Source ArcL2Defs.lean: ArcsAL.Mal
namespace ArcsFold.ArcsAL
open Complex
noncomputable def Mal (M : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((M : ℂ))⁻¹ * ArcsFold.ArcsMV.dpoly ⌊2 * M⌋₊
    (fun m : ℕ => if s0 ∣ m ∧ Nat.Coprime (m / s0) q then α m * χ (m / s0 : ℕ) else 0) t

end ArcsFold.ArcsAL

-- Source ArcL2Defs.lean: ArcsAL.Nbe
namespace ArcsFold.ArcsAL
open Complex
noncomputable def Nbe (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ArcsFold.ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χ k) t

end ArcsFold.ArcsAL

-- Source ArcL2Targets.lean: ArcsAL.MvMajBody
namespace ArcsFold.ArcsAL
open ArcsFold.ArcsMV
def MvMajBody : Prop :=
  ∀ C cX : ℝ, 0 ≤ C → 0 < cX → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (M N T0 T : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x → 0 ≤ T →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        K * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))

end ArcsFold.ArcsAL

-- Source ArcL2Targets.lean: ArcsAL.ArcL2Body
namespace ArcsFold.ArcsAL
open ArcsFold.ArcsMV
def ArcL2Body : Prop :=
  ∀ Bq Bt C Ad κ ϑ cX : ℝ, 0 < Bq → 0 < Bt → 0 ≤ C → 0 < Ad → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 →
    0 < cX →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
        (α β : ℤ → ℂ),
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) → (∀ p : ℕ, ‖w p‖ ≤ 1) →
        Adm x κ M α →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)

end ArcsFold.ArcsAL

-- Source EngineB.lean: Engine.BFirst
namespace ArcsFold.Engine
noncomputable def BFirst (K0 : ℕ) (hK0 : 1 ≤ K0) (X : ArcsFold.Dirty.Data)
    (hX : X.K = K0) : ℝ :=
  Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)))

end ArcsFold.Engine

-- Source EngineB.lean: Engine.BHyp
namespace ArcsFold.Engine
def BHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : ArcsFold.Dirty.Data) (hX : X.K = K0) (k : ArcsFold.Dirty.Kern) : Prop :=
  (∀ i : Fin X.K,
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) ∧
  (X.J : ℝ) ≤ L ^ κ ∧
  1 ≤ k.Y ∧ BFirst K0 hK0 X hX ≤ cY * k.Y

end ArcsFold.Engine

-- Source RootTargets461.lean: EngineRoot.RootHyp
namespace ArcsFold.EngineRoot
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine
def RootHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern) : Prop :=
  BHyp K0 hK0 c κ Cflat cY L X hX k ∧ (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) ∧
  Real.log k.Y ≤ cθ * L ^ θ ∧ k.cmp = cmpM1 L A0 k.Y ∧
  (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = ψ

end ArcsFold.EngineRoot

-- Source EndDefs.lean: EngineEnd.sig
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
noncomputable def sig (σ : ℕ → ℂ) (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, σ p

end ArcsFold.EngineEnd

-- Source EndDefs.lean: EngineEnd.Tup
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
abbrev Tup (X : Data) : Type := (i : Fin X.K) → {p : ℕ // p ∈ P X i}

end ArcsFold.EngineEnd

-- Source EndDefs.lean: EngineEnd.aval
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
def aval {X : Data} (a : Tup X) : ℕ := ∏ i, (a i).1

end ArcsFold.EngineEnd



/-!
# The analytic reductions of the major arcs (ArcRed; the paper lines 1043-1075). Definitions.

Imports the frozen `ArcL2Targets` (namespace `ArcsAL`: `Mal`, `Nbe`, `Adm`, `MvMajBody`, `ArcL2Body`) and the
frozen `HeadDefs` (through it `EndDefs`: `ArcsFold.EngineEnd.Tup`, `aval`, `sig`; `DirtyDefs`: `ArcsFold.Dirty.Data`, `Kern`,
`P`, `Vb`; `EngineB`: `ArcsFold.Engine.BHyp`; `RootTargets461`: `ArcsFold.EngineRoot.RootHyp`). Only definitions; no proofs.

The paper's `B_λ` (line 1054) and its analogue in `Q_2` differ only in the data: a coefficient on primes
(`ξ̄ χ_b` or `ξ χ_a`), and the real number in the additive phase (`νλ` or `-νλ`). So one object serves both:

* `Bl X Y η μ ρ t = ∏_i V_i^{-1} · Y^{-1} ∑_{b ∈ A_T} ρ(b) η(b/Y) e(μ b/Y) b^{it}`, with `ρ(b) = sig ρ b`
 the product of `ρ(p)` over the primes of `b`, and `A_T` = `Tup X` (one prime from each band).
 The paper's `B_λ` is `Bl X Y η (νλ) (p ↦ conj ξ(p) · χ_b(p))`.
* `Qp … t = Bl · Mal · Nbe`, the paper's `Q_1` (line 1057); `Q_2` is `Qp` at the second data set.
* `etaNV`, `psiNV`: the smooth cutoffs of the audited non-vacuity instance of Headline
 (`EngineHead.nonvacHEta`, `nonvacHPsi`), repeated here for `NonVacB`.
-/

namespace ArcsFold.ArcsMJ

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd ArcsFold.ArcsAL Complex

/-- `B(t) = ∏_i V_i^{-1} · Y^{-1} ∑_{b ∈ A_T} ρ(b) η(b/Y) e(μ b/Y) b^{it}` (line 1054). -/
noncomputable def Bl (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
    ∑ b : Tup X, sig ρ (aval b) * ((η ((aval b : ℝ) / Y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ)) *
      ((aval b : ℕ) : ℂ) ^ ((t : ℂ) * I)

/-- `Q(t) = B(t) M_α^{(s_0)}(t) N_β(t)` (line 1057). -/
noncomputable def Qp (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) : ℂ :=
  Bl X Y η μ ρ t * Mal M q s0 χm α t * Nbe N q χk β t

/-- A smooth cutoff, positive exactly on `(1, 4)`, equal to `1` on `[2, 3]`. -/
noncomputable def etaNV : ℝ → ℝ :=
  (⟨1, 3 / 2, by norm_num, by norm_num⟩ : ContDiffBump (5 / 2 : ℝ))

/-- A smooth cutoff, equal to `1` on `[-4, 4]`, supported in `[-5, 5]`. -/
noncomputable def psiNV : ℝ → ℝ :=
  (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

end ArcsFold.ArcsMJ
