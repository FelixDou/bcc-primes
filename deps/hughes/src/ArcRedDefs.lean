import ArcL2Targets
import HeadDefs

/-!
# The analytic reductions of the major arcs (ArcRed; the paper lines 1043-1075). Definitions.

Imports the frozen `ArcL2Targets` (namespace `ArcsAL`: `Mal`, `Nbe`, `Adm`, `MvMajBody`, `ArcL2Body`) and the
frozen `HeadDefs` (through it `EndDefs`: `EngineEnd.Tup`, `aval`, `sig`; `DirtyDefs`: `Dirty.Data`, `Kern`,
`P`, `Vb`; `EngineB`: `Engine.BHyp`; `RootTargets461`: `EngineRoot.RootHyp`). Only definitions; no proofs.

The paper's `B_λ` (line 1054) and its analogue in `Q_2` differ only in the data: a coefficient on primes
(`ξ̄ χ_b` or `ξ χ_a`), and the real number in the additive phase (`νλ` or `-νλ`). So one object serves both:

* `Bl X Y η μ ρ t = ∏_i V_i^{-1} · Y^{-1} ∑_{b ∈ A_T} ρ(b) η(b/Y) e(μ b/Y) b^{it}`, with `ρ(b) = sig ρ b`
 the product of `ρ(p)` over the primes of `b`, and `A_T` = `Tup X` (one prime from each band).
 The paper's `B_λ` is `Bl X Y η (νλ) (p ↦ conj ξ(p) · χ_b(p))`.
* `Qp … t = Bl · Mal · Nbe`, the paper's `Q_1` (line 1057); `Q_2` is `Qp` at the second data set.
* `etaNV`, `psiNV`: the smooth cutoffs of the audited non-vacuity instance of Headline
 (`EngineHead.nonvacHEta`, `nonvacHPsi`), repeated here for `NonVacB`.
-/

namespace ArcsMJ

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd ArcsAL Complex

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

end ArcsMJ
