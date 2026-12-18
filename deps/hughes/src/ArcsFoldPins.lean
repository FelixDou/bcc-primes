import ArcsFoldTargets

/-!
# Pins of ArcRed, step 1 (the paper lines 1054, 1057, 640). Statements only; no proofs.

Imports the frozen `ArcRedTargets` and through it `ArcRedDefs` (`ArcsFold.ArcsMJ.Bl`, `Qp`, `etaNV`, `psiNV`),
`ArcL2Targets`, `ArcL2Defs` (`ArcsFold.ArcsAL.Mal`, `Nbe`), `HeadDefs`, `EndDefs` (`ArcsFold.EngineEnd.sig`, `Tup`, `aval`) and
`DirtyDefs` (`ArcsFold.Dirty.Data`, `P`, `Vb`). Every declaration below is a closed `Prop` definition; none is assumed.
`Pins` is their conjunction. Declarations marked (added) are not in the module's list for step 1.

* line 1054: `B_λ(t) = ∏_i V_i^{-1} Y^{-1} ∑_{b ∈ A_T} ξ̄(b) η(b/Y) e(νλ b/Y) χ_b(b) b^{it}`, here `Bl`;
* line 1057: `Q_1 = B_λ M_α^{(s_0)} N_β`, here `Qp`;
* line 640: `η` smooth on `[1, 4]`, `ψ_1 ∈ C_c^∞`, `ψ_1 = 1` on `[-4, 4]`; `etaNV`, `psiNV` are the cutoffs
 `EngineHead.nonvacHEta`, `nonvacHPsi` of Headline (HeadNonvac605.lean lines 13-19, values at
 lines 37 and 56).

A Dirichlet character `χ : DirichletCharacter ℂ q` is a `MulChar (ZMod q) ℂ`; it is applied to a natural `n`
through the cast `ℕ → ZMod q`, written here `χ (n : ZMod q)`. The smoothness order is written
`((⊤ : ℕ∞) : WithTop ℕ∞)`, the `C^∞` order (the same term as `(⊤ : ℕ∞)` in the target shapes).
-/

namespace ArcsFold.ArcsMJPins

open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ

/-- `sig ρ (p1 p2) = ρ p1 · ρ p2` for distinct primes `p1, p2`, and `sig ρ 1 = 1`. -/
def SigMul : Prop :=
  (∀ (ρ : ℕ → ℂ) (p1 p2 : ℕ), p1.Prime → p2.Prime → p1 ≠ p2 → sig ρ (p1 * p2) = ρ p1 * ρ p2) ∧
    (∀ ρ : ℕ → ℂ, sig ρ 1 = 1)

/-- (added) `sig` runs over the prime factors without multiplicity: `sig ρ p = ρ p` and `sig ρ (p ^ 2) = ρ p`
for a prime `p`, and `sig ρ 0 = 1` (`Nat.primeFactors 0 = ∅`). -/
def SigEdge : Prop :=
  (∀ (ρ : ℕ → ℂ) (p : ℕ), p.Prime → sig ρ p = ρ p ∧ sig ρ (p ^ 2) = ρ p) ∧ (∀ ρ : ℕ → ℂ, sig ρ 0 = 1)

/-- For squarefree `n` and a Dirichlet character `χ` modulo `q` (any natural `q`):
`sig (p ↦ conj (ξ p) · χ p) n = conj (sig ξ n) · χ n`, with `χ` applied to naturals through `ℕ → ZMod q`. -/
def SigConjChar : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (n : ℕ), Squarefree n →
    sig (fun p : ℕ => starRingEnd ℂ (ξ p) * χ (p : ZMod q)) n = starRingEnd ℂ (sig ξ n) * χ (n : ZMod q)

/-- (added) A Dirichlet character vanishes at every natural not coprime to its modulus (any natural `q`,
`q = 0` included): `χ (n : ZMod q) = 0`. -/
def CharOff : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ), ¬ Nat.Coprime n q → χ (n : ZMod q) = 0

/-- `Q = B · M_α^{(s_0)} · N_β` (line 1057): `Qp` unfolds to the product, by `rfl`. -/
def QpDef : Prop :=
  ∀ (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ),
    Qp X Y η μ ρ M N q s0 χm χk α β t = Bl X Y η μ ρ t * Mal M q s0 χm α t * Nbe N q χk β t

/-- `etaNV`: `C^∞`, zero outside `(1, 4)`, `etaNV 1 = 0`, `etaNV 2 = 1`, `etaNV 4 = 0`. -/
def EtaNV : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) etaNV ∧ (∀ y : ℝ, (y ≤ 1 ∨ 4 ≤ y) → etaNV y = 0) ∧
    etaNV 1 = 0 ∧ etaNV 2 = 1 ∧ etaNV 4 = 0

/-- (added) `etaNV` is positive on `(1, 4)`, takes values in `[0, 1]`, equals `1` on `[3/2, 7/2]`, and meets the
hypotheses of `ArcL2BBody` and of `RootHyp` (`ηm = 1`) in their exact forms. -/
def EtaNVMore : Prop :=
  (∀ y : ℝ, 1 < y → y < 4 → 0 < etaNV y) ∧ (∀ y : ℝ, 0 ≤ etaNV y ∧ etaNV y ≤ 1) ∧
    (∀ y : ℝ, 3 / 2 ≤ y → y ≤ 7 / 2 → etaNV y = 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) etaNV ∧ (∀ y : ℝ, (y < 1 ∨ 4 < y) → etaNV y = 0) ∧ (∀ y : ℝ, |etaNV y| ≤ 1)

/-- `psiNV`: `C^∞` with compact support, `psiNV 0 = 1`, `psiNV 4 = 1`, `psiNV 5 = 0`. -/
def PsiNV : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) psiNV ∧ HasCompactSupport psiNV ∧
    psiNV 0 = 1 ∧ psiNV 4 = 1 ∧ psiNV 5 = 0

/-- (added) `psiNV = 1` on `[-4, 4]`, `psiNV = 0` where `|x| ≥ 5`, `0 ≤ psiNV ≤ 1`, and the hypotheses of
`KerInv` on `ψ0` in their exact form. -/
def PsiNVMore : Prop :=
  (∀ x : ℝ, |x| ≤ 4 → psiNV x = 1) ∧ (∀ x : ℝ, 5 ≤ |x| → psiNV x = 0) ∧
    (∀ x : ℝ, 0 ≤ psiNV x ∧ psiNV x ≤ 1) ∧ ContDiff ℝ (⊤ : ℕ∞) psiNV ∧ HasCompactSupport psiNV

/-- One explicit value of `Bl` (line 1054). One band, `band = {3, 5}`, so `V = 1/3 + 1/5 = 8/15` and `Tup X` is
the two choices `b = 3`, `b = 5`. With `Y = 1`, `η y = y`, `μ = 1/4`, `ρ 3 = 1`, `ρ p = 2` for `p ≠ 3`, `t = 0`:
`e(3/4) = -i`, `e(5/4) = i`, and `Bl = (15/8)(1·3·(-i) + 2·5·i) = 105 i / 8`. -/
def BlValue : Prop :=
  ∀ X : Data, X.K = 1 → (∀ i : Fin X.K, X.band i = {3, 5}) →
    Bl X 1 (fun y : ℝ => y) (1 / 4) (fun p : ℕ => if p = 3 then 1 else 2) 0 = 105 / 8 * Complex.I

/-- (added) The same data at `Y = 2`, `η y = y`, `μ = 0`, `ρ = 1` and every real `t`:
`Bl = (15/8)(1/2)((3/2) 3^{it} + (5/2) 5^{it})`, with `n^{it} = exp(i t log n)`. -/
def BlValueT : Prop :=
  ∀ X : Data, X.K = 1 → (∀ i : Fin X.K, X.band i = {3, 5}) → ∀ t : ℝ,
    Bl X 2 (fun y : ℝ => y) 0 (fun _ : ℕ => 1) t =
      15 / 32 * (3 * Complex.exp (((t * Real.log 3 : ℝ) : ℂ) * Complex.I) +
        5 * Complex.exp (((t * Real.log 5 : ℝ) : ℂ) * Complex.I))

/-- (added) A data set as in `BlValue` exists, so `BlValue` and `BlValueT` are not vacuous. -/
def BlFixture : Prop := ∃ X : Data, X.K = 1 ∧ ∀ i : Fin X.K, X.band i = {3, 5}

/-- `Bl = 0` when some band has no prime (then `Tup X` is empty). -/
def BlEmpty : Prop :=
  ∀ (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (t : ℝ),
    (∃ i : Fin X.K, ∀ p ∈ X.band i, ¬ p.Prime) → Bl X Y η μ ρ t = 0

/-- The pins of step 1. -/
def Pins : Prop :=
  SigMul ∧ SigEdge ∧ SigConjChar ∧ CharOff ∧ QpDef ∧ EtaNV ∧ EtaNVMore ∧ PsiNV ∧ PsiNVMore ∧ BlValue ∧
    BlValueT ∧ BlFixture ∧ BlEmpty

end ArcsFold.ArcsMJPins
