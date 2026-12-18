import CofDefs

/-!
# CofPlan: the frozen intermediates of Cofactor and the decomposition of `Cof.Main`

Imports the frozen `CofDefs` (namespace `Cof`) by name, and through it `EngAsmDefs` (`EngineAsm.EngineBody`,
`EngineAsm.EngSum`, `EngineAsm.VIn`), `TypeIDefs` (`TypeI.Fb`, `TypeI.TypeIBody`, `TypeI.ApBody`), `RoughDefs`
(`Rough.RoughABody`, `Rough.Zc`), `ArcL2Defs` (`ArcsAL.sPart`, `ArcsAL.rPart`) and `MsDefs` (`ArcsMS.RZ`).
Fresh namespace `CofPlan`. Only definitions and closed `Prop`s; no proofs. the paper lines 571-596.

`L = log x`, `Z = Rough.Zc x κ = exp(L^{1-κ})`, `U = x^{1/5}`, `E = x^{1/100}` (line 214), `s(n) = sPart Z n`,
`r(n) = rPart Z n`, `R_Z = ArcsMS.RZ Z` (`1` iff every prime factor exceeds `Z`; `R_Z(1) = 1`).

* `conv f g n = ∑_{d ∣ n} f(d) g(n/d)`: Dirichlet convolution on `ℕ` (`conv f g 0 = 0`).
* `mu`, `muLe U = μ 1_{n ≤ U}` (the paper's `μ_U`), `muGt U = μ 1_{n > U}` (`μ_{>U}`),
 `eU U = δ - μ_U ⋆ 1`, i.e. `e_U(k) = 1_{k=1} - ∑_{d ∣ k, d ≤ U} μ(d)` (line 574).
* `aU = μ_U R_Z`, `bU = μ_{>U} R_Z`, `eR = e_U R_Z`, at `U = x^{1/5}`, `Z = Zc x κ`.
* `c1 x κ g0 n = 1_{s(n) ≤ E} g0(s(n)) μ(r(n))`: the coefficient left by step (1) (line 573).
 `c2 = 1_{s(n) ≤ E} g0(s(n)) (aU ⋆ aU ⋆ R_Z)(r(n))`: the second term of the identity (Type I, step (3)).
 `c3 = 1_{s(n) ≤ E} g0(s(n)) (bU ⋆ eR)(r(n))`: the third term (Type II, step (4)).
 The identity of step (2) gives `c1 = -c2 + c3` on `n > x` (`Split`): the first term `2 μ_U R_Z` vanishes as
 `r(n) ≥ n/E > U`.
* `Sfa X ξ γ fa ν x c = ∑_{⌊x⌋ < n ≤ ⌊2x⌋} c(n) 𝔉(𝔞n+ν)`, `𝔉 = TypeI.Fb X (sig ξ) γ`: the left side of
 `Cof.CofBody` with `g` replaced by `c` (with `c = g` it is that left side, by `rfl`).
* `BandHyp c θ Cflat x X`: the four band hypotheses of `Cof.CofBody` and `EngineAsm.EngineBody`, word for word.
* `WX X N = #{a ∈ A_T : a ∣ N}` (a majorant of `|𝔉(N)|`).
* `HypSum X ν M N T γ ξ α β`: `EngineAsm.EngSum` with the coupling `T < mk ≤ 2T` inside (step (4): `T = 𝔞x`).
 `cellLo M J j = M + jM/J`; `cellA` restricts `α` to the cell `(a_j, a_{j+1}]` of `(M, 2M]`; `cellB` restricts
 `β` to `T < a_j k`, `a_{j+1} k ≤ 2T`. The inner rectangles `cellA × cellB` (`j < J`) are products, so each is an
 `EngSum` to which `EngineBody` applies (`Adm` allows a subinterval `(M1, M2]`); the coupled pairs left out have
 `mk ∈ (T, (1+1/J)T] ∪ (2T(1-1/J), 2T]`, and are paid by `ShiuTau3`. This is the cut-off device of step (4)
 (the goal allows any device that loses a fixed power of `L`); it needs no Mellin transform.

The statements. Each is closed and is meant to be true exactly as written.
* `PrimeBounds`: `∑_{p ≤ y} 1/p ≤ log log y + C` and `∏_{p ≤ y} (1 - 1/p)^{-1} ≤ C log y` (`y ≥ 3`), and
 `∏_{p ≤ Z} (1 - p^{-1+1/log Z})^{-1} ≤ C log Z` (`Z ≥ e^4`; Rankin's trick in step (1)).
* `FbTau`: `|𝔉(N)| ≤ τ(N)` for `N ≥ 1` when the bands are pairwise disjoint (false at `N = 0` and for
 overlapping bands). `TauMoment`: `∑_{x < n ≤ 2x} τ(𝔞n+ν)^2 ≤ C x L^3`.
* `Reduce`: step (1), both exceptional sets: `‖Sfa g - Sfa c1‖ ≤ C x L^{-A}` under `MobType`.
* `RoughIdentity`: step (2): `μ R_Z = 2 μ_U R_Z - (μ_U R_Z) ⋆ (μ_U R_Z) ⋆ R_Z + (μ_{>U} R_Z) ⋆ (e_U R_Z)` at every
 `n` and for all real `U`, `Z` (`R_Z` is completely multiplicative, so it holds on all of `ℕ`, not only on rough
 `n`), with `e_U(k) = 0` for `1 ≤ k ≤ U` and `|e_U(k)| ≤ τ(k)` for `k ≥ 1`.
* `Split`: `c1 = -c2 + c3` for `x ≥ 1`, `n > ⌊x⌋`.
* `TypeITerm`: step (3): `TypeIBody → ApBody → RoughABody → VIn →` `‖Sfa c2‖ ≤ C x L^{-A}`, for EVERY `K0 ≥ 1`.
* `BandShiu`: `ShiuTau3 →` `∑_{Y < n ≤ Y+H} τ(n)^3 W_X(bn+ν) ≤ C H L^7` for `x ≤ Y ≤ cY x`, `x^{3/4} ≤ H ≤ Y`.
* `CutOff`: step (4), the separation: `ShiuTau3 →` `‖HypSum - ∑_{j < J} EngSum(cellA j, cellB j)‖ ≤ C x L^{C+8-B}`,
 `J = ⌈L^B⌉`, `T = 𝔞x`, for `|α| ≤ 1`, `|β| ≤ L^C` supported on `(M,2M]`, `(N,2N]`.
* `TypeIITerm`: step (4): `EngineBody → ShiuTau3 →` `‖Sfa c3‖ ≤ C x L^{-A}`, with `∃ K0` in the order of `CofBody`.
* `Root`: `Reduce → Split → TypeITerm → TypeIITerm → Cof.Main`: the decomposition. `K0` is the `K0` of
 `TypeIITerm` (one call of `EngineBody`); `TypeITerm` holds for every `K0` since `TypeIBody` and `ApBody` take
 `K0` as an input; `Cflat0` is the larger of the two thresholds (and `≥ 1` for `Reduce`).
* `PlanPins`: values that pin the definitions above.
-/

namespace CofPlan

open Dirty EngineEnd ArcsAL Finset

/-- Dirichlet convolution on `ℕ` as a finite divisor sum: `∑_{d ∣ n} f(d) g(n/d)`; `0` at `n = 0`. -/
noncomputable def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, f d * g (n / d)

/-- `μ`, real valued. -/
noncomputable def mu (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)

/-- `μ_U = μ 1_{n ≤ U}`. -/
noncomputable def muLe (U : ℝ) (n : ℕ) : ℝ := if (n : ℝ) ≤ U then mu n else 0

/-- `μ_{>U} = μ 1_{n > U}`. -/
noncomputable def muGt (U : ℝ) (n : ℕ) : ℝ := if U < (n : ℝ) then mu n else 0

/-- `e_U = δ - μ_U ⋆ 1`: `e_U(k) = 1_{k=1} - ∑_{d ∣ k, d ≤ U} μ(d)` (line 574); `e_U(0) = 0`. -/
noncomputable def eU (U : ℝ) (k : ℕ) : ℝ := (if k = 1 then 1 else 0) - ∑ d ∈ k.divisors, muLe U d

/-- `a_U = μ_U R_Z`, `U = x^{1/5}`, `Z = Zc x κ`. -/
noncomputable def aU (x κ : ℝ) (d : ℕ) : ℝ := muLe (x ^ (1 / 5 : ℝ)) d * ArcsMS.RZ (Rough.Zc x κ) d

/-- `b_U = μ_{>U} R_Z`. -/
noncomputable def bU (x κ : ℝ) (d : ℕ) : ℝ := muGt (x ^ (1 / 5 : ℝ)) d * ArcsMS.RZ (Rough.Zc x κ) d

/-- `e_U R_Z`. -/
noncomputable def eR (x κ : ℝ) (k : ℕ) : ℝ := eU (x ^ (1 / 5 : ℝ)) k * ArcsMS.RZ (Rough.Zc x κ) k

/-- Step (1), line 573: `1_{s(n) ≤ E} g0(s(n)) μ(r(n))`. -/
noncomputable def c1 (x κ : ℝ) (g0 : ℕ → ℂ) (n : ℕ) : ℂ :=
  if (sPart (Rough.Zc x κ) n : ℝ) ≤ x ^ (1 / 100 : ℝ) then
    g0 (sPart (Rough.Zc x κ) n) * ((ArithmeticFunction.moebius (rPart (Rough.Zc x κ) n) : ℤ) : ℂ)
  else 0

/-- The second term (Type I): `1_{s(n) ≤ E} g0(s(n)) (a_U ⋆ a_U ⋆ R_Z)(r(n))`. -/
noncomputable def c2 (x κ : ℝ) (g0 : ℕ → ℂ) (n : ℕ) : ℂ :=
  if (sPart (Rough.Zc x κ) n : ℝ) ≤ x ^ (1 / 100 : ℝ) then
    g0 (sPart (Rough.Zc x κ) n) *
      ((conv (conv (aU x κ) (aU x κ)) (ArcsMS.RZ (Rough.Zc x κ)) (rPart (Rough.Zc x κ) n) : ℝ) : ℂ)
  else 0

/-- The third term (Type II): `1_{s(n) ≤ E} g0(s(n)) (b_U ⋆ e_U R_Z)(r(n))`. -/
noncomputable def c3 (x κ : ℝ) (g0 : ℕ → ℂ) (n : ℕ) : ℂ :=
  if (sPart (Rough.Zc x κ) n : ℝ) ≤ x ^ (1 / 100 : ℝ) then
    g0 (sPart (Rough.Zc x κ) n) * ((conv (bU x κ) (eR x κ) (rPart (Rough.Zc x κ) n) : ℝ) : ℂ)
  else 0

/-- `∑_{⌊x⌋ < n ≤ ⌊2x⌋} c(n) 𝔉(𝔞n+ν)`, the sum of `Cof.CofBody` with the coefficient `c`. -/
noncomputable def Sfa (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (c : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, c n * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)

/-- The four band hypotheses of `Cof.CofBody` (and of `EngineAsm.EngineBody`), word for word. -/
def BandHyp (c θ Cflat x : ℝ) (X : Data) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
    (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
    (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
    (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

open Classical in
/-- `W_X(N) = #{a ∈ A_T : a ∣ N}`, for an integer `N`. -/
noncomputable def WX (X : Data) (N : ℤ) : ℝ :=
  ∑ a : Tup X, if ((aval a : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0

open Classical in
/-- `EngineAsm.EngSum` with the coupling `T < mk ≤ 2T`:
`∑_a ξ(a) ∑_{1 ≤ m ≤ 2M} ∑_{1 ≤ k ≤ 2N} 1_{T < mk ≤ 2T} 1_{a ∣ mk+ν} γ((mk+ν)/a) α_m β_k`. -/
noncomputable def HypSum (X : Data) (ν : ℤ) (M N T : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if T < ((m * kk : ℤ) : ℝ) ∧ ((m * kk : ℤ) : ℝ) ≤ 2 * T ∧ ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
        γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk
      else 0

/-- `a_j = M + jM/J`, the left end of the `j`-th of the `J` cells of `(M, 2M]`. -/
noncomputable def cellLo (M : ℝ) (J j : ℕ) : ℝ := M + (j : ℝ) * M / (J : ℝ)

/-- `α` restricted to the cell `(a_j, a_{j+1}]`. -/
noncomputable def cellA (M : ℝ) (J j : ℕ) (α : ℤ → ℂ) (m : ℤ) : ℂ :=
  if cellLo M J j < (m : ℝ) ∧ (m : ℝ) ≤ cellLo M J (j + 1) then α m else 0

/-- `β` restricted to `T < a_j k` and `a_{j+1} k ≤ 2T`. -/
noncomputable def cellB (M T : ℝ) (J j : ℕ) (β : ℤ → ℂ) (k : ℤ) : ℂ :=
  if T < cellLo M J j * (k : ℝ) ∧ cellLo M J (j + 1) * (k : ℝ) ≤ 2 * T then β k else 0

/-- Mertens upper bounds, for use wherever a sum or product over primes is bounded (from the Mertens pack). -/
def PrimeBounds : Prop :=
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + C) ∧
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∏ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ C * Real.log y) ∧
  (∃ C : ℝ, ∀ Z : ℝ, Real.exp 4 ≤ Z →
    ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + 1 / Real.log Z))⁻¹ ≤ C * Real.log Z)

/-- `|𝔉(N)| ≤ τ(N)` for `N ≥ 1`, when the bands are pairwise disjoint. -/
def FbTau : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ), (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) →
    (∀ n : ℕ, ‖ξ n‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
    ∀ N : ℕ, 1 ≤ N → ‖TypeI.Fb X ξ γ N‖ ≤ (N.divisors.card : ℝ)

/-- `∑_{x < n ≤ 2x} τ(𝔞n+ν)^2 ≪ x L^3` (step (1)). -/
def TauMoment : Prop :=
  ∀ (fa : ℕ) (ν : ℤ), 1 ≤ fa → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (((((fa : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℝ)) ^ 2 ≤
      C * x * Real.log x ^ (3 : ℝ)

/-- Step (1), both exceptional sets (`s(n) > E`; `r(n)` not squarefree). -/
def Reduce : Prop :=
  ∀ (c κ θ A : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (ξ γ g g0 : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → Cof.MobType x κ g g0 →
          ‖Sfa X ξ γ fa ν x g - Sfa X ξ γ fa ν x (c1 x κ g0)‖ ≤ C * x * Real.log x ^ (-A)

/-- Step (2), exact, for all real `U`, `Z` and every `n`; with `e_U = 0` on `[1, U]` and `|e_U| ≤ τ`. -/
def RoughIdentity : Prop :=
  (∀ (U Z : ℝ) (n : ℕ),
    mu n * ArcsMS.RZ Z n =
      2 * (muLe U n * ArcsMS.RZ Z n)
        - conv (conv (fun d => muLe U d * ArcsMS.RZ Z d) (fun d => muLe U d * ArcsMS.RZ Z d))
            (ArcsMS.RZ Z) n
        + conv (fun d => muGt U d * ArcsMS.RZ Z d) (fun k => eU U k * ArcsMS.RZ Z k) n) ∧
  (∀ (U : ℝ) (k : ℕ), 1 ≤ k → (k : ℝ) ≤ U → eU U k = 0) ∧
  (∀ (U : ℝ) (k : ℕ), 1 ≤ k → |eU U k| ≤ (k.divisors.card : ℝ))

/-- Step (2) applied: `c1 = -c2 + c3` for `n > x ≥ 1` (the first term vanishes as `r(n) ≥ n/E > U`). -/
def Split : Prop :=
  ∀ (x κ : ℝ) (g0 : ℕ → ℂ) (n : ℕ), 1 ≤ x → ⌊x⌋₊ < n → c1 x κ g0 n = -c2 x κ g0 n + c3 x κ g0 n

/-- Step (3): the Type I term, for every `K0 ≥ 1`. -/
def TypeITerm : Prop :=
  TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody → EngineAsm.VIn →
  ∀ (c κ θ A : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ K0 : ℕ, 1 ≤ K0 → ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ g0 : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → (∀ n : ℕ, ‖g0 n‖ ≤ 1) →
          ‖Sfa X ξ γ fa ν x (c2 x κ g0)‖ ≤ C * x * Real.log x ^ (-A)

/-- Shiu's bound summed over the band tuples: `∑_{Y < n ≤ Y+H} τ(n)^3 W_X(bn+ν) ≪ H L^7`. -/
def BandShiu : Prop :=
  Cof.ShiuTau3 →
  ∀ (c θ cY : ℝ) (K0 b : ℕ), 2 ≤ c → 0 < θ → θ < 1 → 1 ≤ cY → 1 ≤ b →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0), BandHyp c θ Cflat x X →
          ∀ Y H : ℝ, x ≤ Y → Y ≤ cY * x → x ^ (3 / 4 : ℝ) ≤ H → H ≤ Y →
            ∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊, ((n.divisors.card : ℝ)) ^ 3 * WX X ((b : ℤ) * (n : ℤ) + ν) ≤
              C * H * Real.log x ^ (7 : ℝ)

/-- Step (4), the separation of `x < mk/𝔞 ≤ 2x` (`T = 𝔞x`) by `J = ⌈L^B⌉` inner rectangles. -/
def CutOff : Prop :=
  Cof.ShiuTau3 →
  ∀ (c θ B C : ℝ) (K0 fa : ℕ), 2 ≤ c → 0 < θ → θ < 1 → 0 < B → 0 ≤ C → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Cc x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
          BandHyp c θ Cflat x X → 1 ≤ M → 1 ≤ N →
          (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
          (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
          (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
          (∀ m : ℤ, ‖α m‖ ≤ 1) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
          ‖HypSum X ν M N ((fa : ℝ) * x) γ ξ α β -
              ∑ j ∈ range ⌈Real.log x ^ B⌉₊,
                EngineAsm.EngSum X ν M N γ ξ (cellA M ⌈Real.log x ^ B⌉₊ j α)
                  (cellB M ((fa : ℝ) * x) ⌈Real.log x ^ B⌉₊ j β)‖ ≤
            Cc * x * Real.log x ^ (C + 8 - B)

/-- Step (4): the Type II term, in the quantifier order of `Cof.CofBody` (`fa` before `K0`). -/
def TypeIITerm : Prop :=
  EngineAsm.EngineBody → Cof.ShiuTau3 →
  ∀ (c κ θ A : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ g0 : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → (∀ n : ℕ, ‖g0 n‖ ≤ 1) →
          ‖Sfa X ξ γ fa ν x (c3 x κ g0)‖ ≤ C * x * Real.log x ^ (-A)

/-- The decomposition of the target. -/
def Root : Prop := Reduce → Split → TypeITerm → TypeIITerm → Cof.Main

/-- Values that pin the definitions: `τ(6) = 4` through `conv`; `e_1(6) = -1`, `e_2(6) = 0`, `e_3(6) = 1`,
`e_6(6) = 0`, `e_1(1) = 0`, `e_{1/2}(1) = 1`; `μ_U + μ_{>U} = μ`; `Sfa` with `c = g` is the sum of `CofBody`. -/
def PlanPins : Prop :=
  conv (fun _ => 1) (fun _ => 1) 6 = 4 ∧
  eU 1 6 = -1 ∧ eU 2 6 = 0 ∧ eU 3 6 = 1 ∧ eU 6 6 = 0 ∧ eU 1 1 = 0 ∧ eU (1 / 2) 1 = 1 ∧
  (∀ (U : ℝ) (n : ℕ), muLe U n + muGt U n = mu n) ∧
  (∀ (X : Data) (ξ γ g : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ),
    Sfa X ξ γ fa ν x g =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, g n * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat))

end CofPlan
