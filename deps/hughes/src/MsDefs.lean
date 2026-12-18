import Mathlib

/-!
# lem:mstt and lem:mellin (Mellin; the paper lines 847-879). Definitions.

Four named inputs (not proved here). The first two are verbatim transcriptions of published theorems; the third
is verbatim except that the range `x ≥ 2` is supplied here; the fourth is a weakening of a display that its source
introduces with "it may be shown":

* `KhaleZF`: [Khale, Theorem 1.1] (arXiv:2210.06457v1; Q. J. Math. 75 (2024)): for `q ≥ 3` and any Dirichlet
 character `χ` modulo `q`, primitive or not, `L(σ + it, χ) ≠ 0` for
 `σ ≥ 1 - 1/(10.5 log q + 61.5 (log|t|)^{2/3} (log log|t|)^{1/3})` and `|t| ≥ 10`.
* `FordHurwitz`: [Ford, Theorem 1], second inequality (arXiv:1910.08209):
 `|ζ(σ + it, u) - u^{-s}| ≤ 76.2 t^{4.45 (1-σ)^{3/2}} log^{2/3} t` for `0 < u ≤ 1`, `t ≥ 3`, `1/2 ≤ σ ≤ 1`,
 with `s = σ + it`. Mathlib's `hurwitzZeta (u : UnitAddCircle)` is the classical `ζ(s, u)` for `0 < u ≤ 1`.
* `SWIK`: [Iwaniec–Kowalski, Corollary 5.29, (5.80)]: for any primitive Dirichlet character `χ` modulo `q > 2`,
 `∑_{n ≤ x} χ(n) μ(n) ≪ √q x (log x)^{-A}` for any `A > 0`, the implied constant depending only on `A`
 (ineffective). IK print the range `x ≥ 2` for (5.77)-(5.78) only; it is supplied here for (5.80). The paper cites it
 at line 857. It is also implied by [Montgomery–Vaughan, §11.3.1, Exercise 8], which the book poses without proof.
* `MuPNT`: the prime number theorem for `μ` with a power-of-log saving, `∑_{n ≤ x} μ(n) ≪_A x (log x)^{-A}`
 for `x ≥ 2`; a weakening of [Montgomery–Vaughan, (6.17)], `M(x) ≪ x exp(-c √log x)` for `x ≥ 2`, which the
 book introduces with "it may be shown" after the proof of its Theorem 6.9 (the method with `1/ζ` in place
 of `ζ'/ζ`). The paper cites it at line 857. The target `MuKF` asks for it from `KhaleZF` and `FordHurwitz`.

And the objects of the two lemmas:

* `RZ Z d`: `R_Z(d) = 1_{P^-(d) > Z}` (line 576): `1` if every prime factor of `d` exceeds `Z`, else `0`.
* `MsttBody`: lem:mstt (lines 849-854).
* `MellinBody`: lem:mellin (lines 870-875), with `Z = exp(L^{1-κ})`, `L = log x` (lines 214, 837).
-/

namespace ArcsMS

open Complex Finset

/-- [Khale, Theorem 1.1], verbatim. -/
def KhaleZF : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → ∀ σ t : ℝ, 10 ≤ |t| →
    1 - 1 / (10.5 * Real.log q + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) ≤ σ →
    DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0

/-- [Ford, Theorem 1], second inequality, verbatim (`A = 76.2`, `B = 4.45`). -/
def FordHurwitz : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      76.2 * t ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)

/-- [Iwaniec–Kowalski, Corollary 5.29, (5.80)]: for every `A > 0` one constant `C` serves every primitive
character modulo every `q > 2` and every `x ≥ 2`. -/
def SWIK : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 2 < q → χ.IsPrimitive →
    ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        C * Real.sqrt q * x * Real.log x ^ (-A)

/-- The prime number theorem for `μ` with saving `(log x)^{-A}` for every `A`. -/
def MuPNT : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)

/-- `R_Z(d) = 1_{P^-(d) > Z}` (line 576). `RZ Z 1 = 1`. -/
noncomputable def RZ (Z : ℝ) (d : ℕ) : ℝ :=
  if ∀ p ∈ d.primeFactors, Z < (p : ℝ) then 1 else 0

/-- lem:mstt (lines 849-854): for fixed `0 < α ≤ 1`, `A > 0`, large `X`, every character `χ` of modulus
`q ≤ (log X)^A`, every `|t| ≤ X` and every interval `I ⊂ [X^α, 2X^α]`,
`∑_{ℓ ∈ I} μ(ℓ) χ(ℓ) ℓ^{-1/2-it} ≪_{α,A} X^{α/2} (log X)^{-A}`. The integers of an interval in
`[X^α, 2X^α]` are those of a closed real interval `[a, b]` with `X^α ≤ a`, `b ≤ 2X^α`. -/
def MsttBody : Prop :=
  ∀ α A : ℝ, 0 < α → α ≤ 1 → 0 < A → ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l / (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * X ^ (α / 2) * Real.log X ^ (-A)

/-- lem:mellin (lines 870-875): for fixed `δ, B, C > 0`, `0 < κ < 1` and `A > 0`, large `x`,
`x^δ ≤ D ≤ 2x`, an interval `I ⊂ [D, 2D]`, a character `χ` of modulus `q ≤ L^B` and `|t| ≤ x^C`,
`|∑_{d ∈ I} μ(d) R_Z(d) χ(d) d^{it}| ≪ D L^{-A}`, where `L = log x` and `Z = exp(L^{1-κ})`. -/
def MellinBody : Prop :=
  ∀ δ B C κ A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < κ → κ < 1 → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ D : ℝ, x ^ δ ≤ D → D ≤ 2 * x → ∀ a b : ℝ, D ≤ a → b ≤ 2 * D →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C →
      ‖∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (RZ (Real.exp (Real.log x ^ (1 - κ))) d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I)‖ ≤
        K * D * Real.log x ^ (-A)

end ArcsMS
