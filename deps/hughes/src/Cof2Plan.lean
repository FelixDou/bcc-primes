import Cof2Defs

/-!
# Cof2Plan: the frozen decomposition of `Cof2.Main` (Cofactor2)

Imports the frozen `Cof2Defs` (namespace `Cof2`) by name, and through it `CofDefs`, `EngAsmDefs`, `TypeIDefs`,
`RoughDefs`, `MsDefs`. Fresh namespace `Cof2Plan`. Only definitions and closed `Prop`s; no proofs.
the paper lines 61, 239-243, 598-636.

`L = log x`, `Z = Rough.Zc x κ = exp(L^{1-κ})`, `U = x^{1/5}`, `E = x^{1/100}`, `Q = ⌊x^{9/20}⌋`,
`R_Z = ArcsMS.RZ Z` (`1` iff every prime factor exceeds `Z`; completely multiplicative on `n ≥ 1`),
`𝔉(N) = TypeI.Fb X (sig ξ) γ N`, `N = 𝔞n + ν`. `M0 𝔞 ν = 2𝔞|ν|`: being coprime to `M0` is being coprime to
the paper's `𝔯 = rad(2𝔞ν)`; `Pfr 𝔞 ν w e` is the paper's `e ∣ P_𝔯(w)` (`e` squarefree, coprime to `𝔯`,
every prime factor `≤ w`).

Pieces of `Λ` (Vaughan's identity with both parameters `U`, multiplied by `R_Z`, lines 609-617):
* `pp n = (1 - R_Z(n)) Λ(n)` (the prime powers of primes `≤ Z`),
* `t1 n = ∑_{d ∣ n, d ≤ U} μ(d) R_Z(d) R_Z(n/d) log(n/d)`,
* `t2 n = ∑_{d ∣ n} ∑_{ℓ ∣ n/d, d, ℓ ≤ U} μ(d) Λ(ℓ) R_Z(d) R_Z(ℓ) R_Z(n/(dℓ))`,
* `t3 n = ∑_{d ∣ n, d > U} μ(d) R_Z(d) c_U(n/d) R_Z(n/d)`, `c_U(r) = ∑_{ℓ ∣ r, ℓ > U} Λ(ℓ)`.
Type I weights (after `R_Z(k) = ∑_{e ∣ k, e ∣ P_𝔯(Z)} μ(e)` on `(k, 𝔯) = 1`, truncated at `e ≤ E`):
* `W1a y = ∑_{de = y, d ≤ U} μ(d) R_Z(d) μ_E(e)` (the `log n` part of `T1`),
* `W1 y = -∑_{de = y, d ≤ U} μ(d) R_Z(d) log d μ_E(e)` (the `-log d` part of `T1`, line 619),
* `W2 y = ∑_{dℓe = y, d, ℓ ≤ U} μ(d) Λ(ℓ) R_Z(d) R_Z(ℓ) μ_E(e)` (`T2`),
* `Wmod w y = c(w) μ(y) 1_{y ∣ P_𝔯(w), y ≤ E}` (the model, lines 598-605), `c(w) = Rough.cZ w`,
 where `μ_E(e) = μ(e) 1_{e ∣ P_𝔯(Z), e ≤ E}`.
Sums:
* `Sn c = ∑_{⌊x⌋ < n ≤ ⌊2x⌋} c(n) 𝔉(𝔞n+ν)` (`Sn (Λ - Lw w)` is the sum of `Cof2.Cof2Body`, by `rfl`),
* `TI lam W = ∑_{y ≤ Q} W_y ∑_{⌊x⌋ < n ≤ ⌊2x⌋, y ∣ n, (n, 𝔯) = 1} lam(n) 𝔉(𝔞n+ν)` (`lam = 1` or `log`),
* `MT lam W R0 = ∑_{r ≤ R0} ∑*_{ψ mod r} ψ̄(ν) ∑_{⌊x⌋ < n ≤ ⌊2x⌋, (n, 𝔯) = 1} lam(n) 𝔉(N) ψ(N) V_r(N)`,
 `V_r = TypeI.Vr Q W r`: the main term of Lemma lem:typeI, written in the variable `n`.

The statements (each closed, meant to be true exactly as written):
* `PrimeBounds` : the Mertens consequence: `∑_{p ≤ y} 1/p ≤ log log y + C`, `∏_{p ≤ y} (1-1/p)^{-1} ≤ C log y`.
* `Vaughan` : step (2), exact: `∑ Λ F = ∑ pp F + ∑ t1 F - ∑ t2 F + ∑ t3 F` on `(x, 2x]`, every `F`, `x ≥ 1`.
* `PrimePower` : `‖Sn pp‖ ≤ C x L^{-A}`.
* `ModelTypeI` : step (1): the divisor-sum form of `Lw` on `(n, 𝔯) = 1`, `Lw = 0` on `(n, 𝔯) > 1`, and the
 truncation `‖Sn (Lw w) - TI 1 (Wmod w)‖ ≤ C x L^{-A}`.
* `T12Trunc` : step (4), the truncation for `T1`, `T2`: `‖Sn t1 - Sn t2 - (TI log W1a + TI 1 W1 - TI 1 W2)‖`.
* `T3Engine` : step (3): `EngineBody → ‖Sn t3‖ ≤ C x L^{-A}` (`K0` from the engine; no Shiu).
* `T12TypeI` : step (4): `TypeIBody → ApBody → VIn →` there is ONE exponent `C3` with
 `‖TI lam W - MT lam W L^{B1}‖ ≤ C x L^{C3} L^{-B1/3}` for the four weights, every `K0`, `10 B1 ≤ C_♭`.
* `VrMain` : steps (5)-(6): `RoughABody → VIn →` there is ONE exponent `c0` such that for `B1 ≥ A + c0`
 and `L^{2B1} ≤ w ≤ Z`: `MT log W1a`, `MT 1 W2` and `MT 1 W1 - MT 1 (Wmod w)` are `≤ C x L^{-A}`.
* `Root` : the decomposition: the seven statements above give `Cof2.Main`, with `B = 2 B1`,
 `B1 = 3A + 3|C3| + |c0| + 3` (depending on `A` only, through `C3` and `c0`). `ShiuTau3` is not used.
* `PlanPins` : values that pin the definitions above.
-/

namespace Cof2Plan

open Dirty EngineEnd Finset

/-- `μ`, real valued. -/
noncomputable def mu (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)

/-- `M0 = 2 𝔞 |ν|` (same prime factors as `𝔯 = rad(2𝔞ν)`). -/
def M0 (fa : ℕ) (ν : ℤ) : ℕ := 2 * fa * ν.natAbs

/-- `e ∣ P_𝔯(w)`: `e` squarefree, coprime to `2𝔞ν`, and every prime factor of `e` is at most `w`. -/
def Pfr (fa : ℕ) (ν : ℤ) (w : ℝ) (e : ℕ) : Prop :=
  Squarefree e ∧ Nat.Coprime e (M0 fa ν) ∧ ∀ p ∈ e.primeFactors, (p : ℝ) ≤ w

/-- `c_U(r) = ∑_{ℓ ∣ r, ℓ > U} Λ(ℓ)`. -/
noncomputable def cU (U : ℝ) (r : ℕ) : ℝ :=
  ∑ l ∈ r.divisors, if U < (l : ℝ) then ArithmeticFunction.vonMangoldt l else 0

/-- `(1 - R_Z(n)) Λ(n)`. -/
noncomputable def pp (x κ : ℝ) (n : ℕ) : ℝ :=
  (1 - ArcsMS.RZ (Rough.Zc x κ) n) * ArithmeticFunction.vonMangoldt n

/-- `t1 n = ∑_{d ∣ n, d ≤ U} μ(d) R_Z(d) R_Z(n/d) log(n/d)`. -/
noncomputable def t1 (x κ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then
    mu d * ArcsMS.RZ (Rough.Zc x κ) d * (ArcsMS.RZ (Rough.Zc x κ) (n / d) * Real.log ((n / d : ℕ) : ℝ))
  else 0

/-- `t2 n = ∑_{d ∣ n} ∑_{ℓ ∣ n/d} 1_{d ≤ U, ℓ ≤ U} μ(d) Λ(ℓ) R_Z(d) R_Z(ℓ) R_Z(n/(dℓ))`. -/
noncomputable def t2 (x κ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, ∑ l ∈ (n / d).divisors,
    if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) ∧ (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      mu d * ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) d * ArcsMS.RZ (Rough.Zc x κ) l *
        ArcsMS.RZ (Rough.Zc x κ) (n / d / l)
    else 0

/-- `t3 n = ∑_{d ∣ n, d > U} μ(d) R_Z(d) c_U(n/d) R_Z(n/d)`. -/
noncomputable def t3 (x κ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if x ^ (1 / 5 : ℝ) < (d : ℝ) then
    mu d * ArcsMS.RZ (Rough.Zc x κ) d * (cU (x ^ (1 / 5 : ℝ)) (n / d) * ArcsMS.RZ (Rough.Zc x κ) (n / d))
  else 0

open Classical in
/-- `μ_E(e) = μ(e) 1_{e ∣ P_𝔯(w), e ≤ E}`, `E = x^{1/100}`. -/
noncomputable def muE (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (e : ℕ) : ℝ :=
  if Pfr fa ν w e ∧ (e : ℝ) ≤ x ^ (1 / 100 : ℝ) then mu e else 0

/-- `W1a y = ∑_{de = y, d ≤ U} μ(d) R_Z(d) μ_E(e)` (`P_𝔯(Z)`). -/
noncomputable def W1a (x κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ) : ℝ :=
  ∑ d ∈ y.divisors, (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0) *
    muE x fa ν (Rough.Zc x κ) (y / d)

/-- `W1 y = -∑_{de = y, d ≤ U} μ(d) R_Z(d) log d μ_E(e)` (line 619). -/
noncomputable def W1 (x κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ) : ℝ :=
  -∑ d ∈ y.divisors,
    (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d * Real.log (d : ℝ) else 0) *
      muE x fa ν (Rough.Zc x κ) (y / d)

/-- `W2 y = ∑_{dℓe = y, d, ℓ ≤ U} μ(d) Λ(ℓ) R_Z(d) R_Z(ℓ) μ_E(e)`. -/
noncomputable def W2 (x κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ) : ℝ :=
  ∑ d ∈ y.divisors, (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0) *
    ∑ l ∈ (y / d).divisors,
      (if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l
        else 0) * muE x fa ν (Rough.Zc x κ) (y / d / l)

/-- `Wmod w y = c(w) μ(y) 1_{y ∣ P_𝔯(w), y ≤ E}` (the model as a Type I form, lines 598-605). -/
noncomputable def Wmod (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (y : ℕ) : ℝ := Rough.cZ w * muE x fa ν w y

/-- `∑_{⌊x⌋ < n ≤ ⌊2x⌋} c(n) 𝔉(𝔞n+ν)`. -/
noncomputable def Sn (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (c : ℕ → ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((c n : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)

/-- `∑_{y ≤ Q} W_y ∑_{⌊x⌋ < n ≤ ⌊2x⌋, y ∣ n, (n, 2𝔞ν) = 1} lam(n) 𝔉(𝔞n+ν)`. -/
noncomputable def TI (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) : ℂ :=
  ∑ y ∈ Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊, ((W y : ℝ) : ℂ) *
    ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => y ∣ n ∧ Nat.Coprime n (M0 fa ν)),
      ((lam n : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)

open Classical in
/-- The main term of Lemma lem:typeI in the variable `n`, `N = 𝔞n + ν`:
`∑_{r ≤ R0} ∑*_{ψ mod r} ψ̄(ν) ∑_{⌊x⌋ < n ≤ ⌊2x⌋, (n, 2𝔞ν) = 1} lam(n) 𝔉(N) ψ(N) V_r(N)`, `r = j + 1`. -/
noncomputable def MT (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) (R0 : ℝ) : ℂ :=
  ∑ j ∈ range ⌊R0⌋₊,
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
        ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)),
          ((lam n : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) *
            ψ ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ZMod (j + 1)) *
            TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1)
              (((fa : ℤ) * (n : ℤ) + ν).toNat)

/-- The four band hypotheses of `Cof2.Cof2Body` (and of `EngineAsm.EngineBody`), word for word. -/
def BandHyp (c θ Cflat x : ℝ) (X : Data) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
    (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
    (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
    (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

/-- The Mertens consequence (from the pack of Mertens), primes filtered from `Icc 1 ⌊y⌋`. -/
def PrimeBounds : Prop :=
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + C) ∧
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∏ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ C * Real.log y)

/-- Step (2), exact: Vaughan's identity with both parameters `U = x^{1/5}`, multiplied by `R_Z`, for every `F`
on `(x, 2x]`, with the prime powers of primes `≤ Z` written out (`pp`). Every real `κ` (so every real `Z`). -/
def Vaughan : Prop :=
  ∀ (x κ : ℝ) (F : ℕ → ℂ), 1 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * F n =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((pp x κ n : ℝ) : ℂ) * F n
        + ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((t1 x κ n : ℝ) : ℂ) * F n
        - ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((t2 x κ n : ℝ) : ℂ) * F n
        + ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((t3 x κ n : ℝ) : ℂ) * F n

/-- The prime powers of primes `≤ Z`: `‖Sn pp‖ ≤ C x L^{-A}`, for every `K0` and every `C_♭ > 0`. -/
def PrimePower : Prop :=
  ∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ‖Sn X ξ γ fa ν x (pp x κ)‖ ≤ C * x * Real.log x ^ (-A)

open Classical in
/-- Step (1): (i) `Lw w n = c(w) ∑_{e ∣ n, e ∣ P_𝔯(w)} μ(e)` for `(n, 2𝔞ν) = 1`; (ii) `Lw w n = 0` for `n ≥ 1`,
`(n, 2𝔞ν) > 1` and `w ≥ 2𝔞|ν|`; (iii) the truncation at `e ≤ E`: `‖Sn (Lw w) - TI 1 (Wmod w)‖ ≤ C x L^{-A}`
for `L ≤ w ≤ Z`, every `K0` and every `C_♭ > 0`. -/
def ModelTypeI : Prop :=
  (∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), Nat.Coprime n (M0 fa ν) →
    Cof2.Lw w n = Rough.cZ w * ∑ e ∈ n.divisors, (if Pfr fa ν w e then mu e else 0)) ∧
  (∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), 1 ≤ n → ¬ Nat.Coprime n (M0 fa ν) → ((M0 fa ν : ℕ) : ℝ) ≤ w →
    Cof2.Lw w n = 0) ∧
  (∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖Sn X ξ γ fa ν x (Cof2.Lw w) - TI X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w)‖ ≤
            C * x * Real.log x ^ (-A))

/-- Step (4), the truncation of `R_Z(k) = ∑_{e ∣ k, e ∣ P_𝔯(Z)} μ(e)` at `e ≤ E` in `T1` and `T2`. -/
def T12Trunc : Prop :=
  ∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ‖Sn X ξ γ fa ν x (t1 x κ) - Sn X ξ γ fa ν x (t2 x κ) -
              (TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) +
                TI X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) - TI X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν))‖ ≤
            C * x * Real.log x ^ (-A)

/-- Step (3): `T3` by Theorem thm:engine (`m = 𝔞d`, `α_m = μ(d) R_Z(d) 1_{d > U}`, `β_k = c_U(k) R_Z(k)`),
in the quantifier order of `Cof2.Cof2Body` (`𝔞` and `A` before `K0`). No `ShiuTau3`. -/
def T3Engine : Prop :=
  EngineAsm.EngineBody →
  ∀ (c κ θ A : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ‖Sn X ξ γ fa ν x (t3 x κ)‖ ≤ C * x * Real.log x ^ (-A)

/-- Step (4): Lemma lem:typeI on the classes of `N` modulo `2𝔞²|ν|`, for the four weights, with `R0 = L^{B1}`.
ONE exponent `C3` (chosen before every other parameter) serves all `c, κ, θ, 𝔞, K0, B1, C_♭, ν`. -/
def T12TypeI : Prop :=
  TypeI.TypeIBody → TypeI.ApBody → EngineAsm.VIn →
  ∃ C3 : ℝ, ∀ (c κ θ : ℝ) (fa K0 : ℕ) (B1 : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa →
    1 ≤ K0 → 0 ≤ B1 → ∀ Cflat : ℝ, 0 < Cflat → 10 * B1 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) -
              MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) ∧
          ‖TI X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) -
              MT X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) ∧
          ‖TI X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) -
              MT X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) ∧
          ‖TI X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) -
              MT X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))

/-- Steps (5)-(6): the functions `V_r` by Lemma lem:rough (weak form) and the comparison with the model:
ONE exponent `c0` (chosen before every other parameter) such that for `B1 ≥ A + c0`, `R0 = L^{B1}` and
`R0² ≤ w ≤ Z`, the main terms of `T1`'s `log n` part and of `T2` are small and the main terms of `T1`'s
`-log d` part and of the model agree, up to `C x L^{-A}`. -/
def VrMain : Prop :=
  Rough.RoughABody → EngineAsm.VIn →
  ∃ c0 : ℝ, ∀ (c κ θ A : ℝ) (fa K0 : ℕ) (B1 : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A →
    1 ≤ fa → 1 ≤ K0 → A + c0 ≤ B1 → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ^ (2 * B1) ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ (-A) ∧
          ‖MT X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) (Real.log x ^ B1)‖ ≤ C * x * Real.log x ^ (-A) ∧
          ‖MT X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) (Real.log x ^ B1) -
              MT X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) (Real.log x ^ B1)‖ ≤ C * x * Real.log x ^ (-A)

/-- The decomposition of the target: the seven statements give `Cof2.Main` (`ShiuTau3` unused). -/
def Root : Prop :=
  Vaughan → PrimePower → ModelTypeI → T12Trunc → T3Engine → T12TypeI → VrMain → Cof2.Main

/-- Values that pin the definitions: `M0 3 (-2) = 12`; `c_U` at `U = 2`, `r = 12` is `Λ(3) + Λ(4) + Λ(6) + Λ(12)
= log 3 + log 2`; `Pfr` true at `e = 5`, false at `e = 3` (divides `M0 = 12`), at `e = 25` (not squarefree) and at
`e = 7` with `w = 6`; `Sn` with `c = Λ - Lw w` is the sum of `Cof2.Cof2Body`; `TI` at `W = 0` is `0`. -/
def PlanPins : Prop :=
  M0 3 (-2) = 12 ∧
  cU 2 12 = Real.log 3 + Real.log 2 ∧
  Pfr 3 (-2) 6 5 ∧ ¬ Pfr 3 (-2) 6 3 ∧ ¬ Pfr 3 (-2) 6 25 ∧ ¬ Pfr 3 (-2) 6 7 ∧
  (∀ (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x w : ℝ),
    Sn X ξ γ fa ν x (fun n => ArithmeticFunction.vonMangoldt n - Cof2.Lw w n) =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) ∧
  (∀ (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam : ℕ → ℝ),
    TI X ξ γ fa ν x lam (fun _ => 0) = 0)

end Cof2Plan
