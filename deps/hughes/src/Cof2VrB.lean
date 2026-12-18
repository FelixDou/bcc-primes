import Cof2Vr

/-!
# Cof2VrB: the second level of the split of `Cof2Plan.VrMain` (Cofactor2)

Imports the frozen `Cof2Vr` (and through it `Cof2Plan`). Fresh namespace `Cof2VrB`. Only closed `Prop`s; NO new
definitions (weights are written out inline, as in `Cof2Vr`) and no proofs. The four pieces of `Cof2Vr` are to be
proved from these (gate `--uses`), each proof gate-sized:
* `Cof2Vr.VrSum` <- `FbMoment`, `CondCount`;
* `Cof2Vr.VrW1aPt` <- `VrFactor`, `SmoothL1` (and `RoughABody` for `Dsum`);
* `Cof2Vr.VrW2Pt` <- `VrFactor`, `SmoothL1`, `W2Defect`;
* `Cof2Vr.VrW1modPt` <- `VrFactor`, `CZPoly`, `SmoothTail`, `EulerEP`;
* `SmoothL1`, `CZPoly`, `W2Defect` <- `InvTotient`; `SmoothTail` <- `CZPoly`.
Proof text: n76 Lemmas 1 (`InvTotient`, `SmoothL1`), 2a-2c (`FbMoment`), 3 (`CondCount`), 4 (`CZPoly`),
5a-5b and (EP) (`EulerEP`), 5c (`SmoothTail`), 6a (`VrFactor`), 6b (`W2Defect`).

`S_{t,E}(N,r) = TypeI.Vr Q (muE x fa ν t) r N` (the smooth sum with the cutoff `e ≤ E = x^{1/100}`), and the
complete smooth sum `S_{t,∞}(N,r) = ∑ μ(e)/φ(e)` over the divisors `e` of `primorial ⌊t⌋` (the squarefree `e` with
every prime factor `≤ t`) with `(e, 2𝔞|ν|) = 1`, `r ∣ e`, `(e, N) = 1`.
-/

namespace Cof2VrB

open Dirty EngineEnd Finset Cof2Plan

/-- n76 Lemma 1: `∑_{n ≤ H} 1/φ(n) ≤ e (1 + log H)` for `H ≥ 1`. -/
def InvTotient : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∑ n ∈ Icc 1 ⌊H⌋₊, (1 : ℝ) / (n.totient : ℝ) ≤ Real.exp 1 * (1 + Real.log H)

/-- n76 Lemma 2c with VIn: the two weighted first moments of `𝔉 = TypeI.Fb X (sig ξ) γ`,
`∑_{N ≤ Y} |𝔉(N)| g(N) ≤ C Y` and `∑_{N ≤ Y} |𝔉(N)| g(N) T_w(N) ≤ C Y / w`, for every `Y ≥ 1`, `w ≥ 2`. -/
def FbMoment : Prop :=
  EngineAsm.VIn →
  ∀ (c θ : ℝ) (K0 : ℕ), 2 ≤ c → ∀ Cflat : ℝ, 0 < Cflat →
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
        ∀ Y w : ℝ, 1 ≤ Y → 2 ≤ w →
          ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) ≤ C * Y ∧
          ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
              (∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) ≤ C * Y / w

open Classical in
/-- n76 Lemma 3 (crude form): with `#prim(r)` the number of primitive characters mod `r`,
`∑_{r ≤ R} #prim(r) ≤ R²` and `∑_{r ≤ R} #prim(r) τ(r)/φ(r) ≤ R (1 + log R)`, `r = j + 1`. -/
def CondCount : Prop :=
  ∀ R : ℝ, 1 ≤ R →
    ∑ j ∈ range ⌊R⌋₊,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) ≤
      R ^ 2 ∧
    ∑ j ∈ range ⌊R⌋₊,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) *
          (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) ≤
      R * (1 + Real.log R)

/-- n76 Lemma 6a: the exact factorizations, for `1 ≤ r ≤ Z` and `N ≥ 1`, once `x^{41/100} ≤ Q`:
`V_r(W1a) = Dsum · S_{Z,E}`, `V_r(W1) = Esum · S_{Z,E}`, `V_r(W2) = J_N · S_{Z,E}` with
`J_N = ∑_{d, ℓ ≤ U, (dℓ, N) = 1} μ(d) R_Z(d) Λ(ℓ) R_Z(ℓ) / φ(dℓ)` (totient of the product, not of the factors). -/
def VrFactor : Prop :=
  ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (κ : ℝ) (fa : ℕ) (ν : ℤ) (r N : ℕ), 1 ≤ r →
    (r : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → 1 ≤ N →
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1a x κ fa ν y : ℝ) : ℂ)) r N =
        ((Rough.Dsum x κ N : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N ∧
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1 x κ fa ν y : ℝ) : ℂ)) r N =
        ((Rough.Esum x κ N : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N ∧
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W2 x κ fa ν y : ℝ) : ℂ)) r N =
        (((∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
            ∑ l ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun l : ℕ => Nat.Coprime l N),
              mu d * ArcsMS.RZ (Rough.Zc x κ) d * ArithmeticFunction.vonMangoldt l *
                ArcsMS.RZ (Rough.Zc x κ) l / ((d * l).totient : ℝ)) : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N

/-- n76 Lemma 1 applied to the smooth sum: `‖S_{t,E}(N,r)‖ ≤ C L`, uniformly in `𝔞, ν, t, r, N`. -/
def SmoothL1 : Prop :=
  ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x → ∀ (fa : ℕ) (ν : ℤ) (t : ℝ) (r N : ℕ),
    ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N‖ ≤ C * Real.log x

/-- n76 Lemma 4: `cZ(Z) ≤ C L²` (from RoughABody at `N = 1`, or from `Cof2Plan.PrimeBounds`) and
`|Esum(N)| ≤ C L²` for `N ≥ 1`. -/
def CZPoly : Prop :=
  Rough.RoughABody → ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
    Rough.cZ (Rough.Zc x κ) ≤ C * Real.log x ^ (2 : ℝ) ∧
    ∀ N : ℕ, 1 ≤ N → |Rough.Esum x κ N| ≤ C * Real.log x ^ (2 : ℝ)

/-- n76 Lemma 5c (Rankin): `‖S_{t,E}(N,r) - S_{t,∞}(N,r)‖ ≤ C L^{-J}` for every `J`, uniformly in
`2 ≤ t ≤ Z` and in `𝔞, ν, r, N`. -/
def SmoothTail : Prop :=
  Rough.RoughABody → ∀ κ J : ℝ, 0 < κ → κ < 1 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
    ∀ (fa : ℕ) (ν : ℤ) (t : ℝ) (r N : ℕ), 2 ≤ t → t ≤ Real.exp (Real.log x ^ (1 - κ)) →
      ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N -
          (((∑ e ∈ (primorial ⌊t⌋₊).divisors.filter
              (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N),
              mu e / (e.totient : ℝ)) : ℝ) : ℂ)‖ ≤
        C * Real.log x ^ (-J)

/-- n76 Lemmas 5a, 5b and (EP), finite (no `x`): for `max(2𝔞|ν|, 3) ≤ w ≤ t`, `1 ≤ r ≤ w`, `N ≥ 1`,
with `S(s) = S_{s,∞}(N,r)`, `b = τ(r)/φ(r)`, `g = g(N)`, `C_M = ∏_{p ∣ 2𝔞|ν|} p/(p-1)`:
`|S(t)| ≤ b`, `cZ(t) |S(t)| ≤ C_M b g`, and `|cZ(t) S(t) - cZ(w) S(w)| ≤ C_M b g (8/w + 2 T_w(N))`. -/
def EulerEP : Prop :=
  ∀ (fa : ℕ) (ν : ℤ), 1 ≤ fa → ν ≠ 0 → ∀ (t w : ℝ) (r N : ℕ), 3 ≤ w → ((M0 fa ν : ℕ) : ℝ) ≤ w → w ≤ t →
    1 ≤ r → (r : ℝ) ≤ w → 1 ≤ N →
    let S : ℝ → ℝ := fun s => ∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
        (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)
    let b : ℝ := (r.divisors.card : ℝ) / (r.totient : ℝ)
    let g : ℝ := ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))
    let CM : ℝ := ∏ p ∈ (M0 fa ν).primeFactors, (p : ℝ) / ((p : ℝ) - 1)
    |S t| ≤ b ∧ Rough.cZ t * |S t| ≤ CM * b * g ∧
      |Rough.cZ t * S t - Rough.cZ w * S w| ≤
        CM * b * g * (8 / w + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ))

/-- n76 Lemma 6b: `J_N = Dsum(N) H_N + Δ_N` with `0 ≤ H_N ≤ C L²` and `|Δ_N| ≤ C L²/Z²`, hence
`|J_N| ≤ C L² |Dsum(N)| + C L² / Z²` for `N ≥ 1`. -/
def W2Defect : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x → ∀ N : ℕ, 1 ≤ N →
    |∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ∑ l ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun l : ℕ => Nat.Coprime l N),
          mu d * ArcsMS.RZ (Rough.Zc x κ) d * ArithmeticFunction.vonMangoldt l *
            ArcsMS.RZ (Rough.Zc x κ) l / ((d * l).totient : ℝ)| ≤
      C * Real.log x ^ (2 : ℝ) * |Rough.Dsum x κ N| +
        C * Real.log x ^ (2 : ℝ) / Real.exp (Real.log x ^ (1 - κ)) ^ 2

end Cof2VrB
