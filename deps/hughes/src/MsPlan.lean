import MsTargets

/-!
# Mellin: required intermediates and the decomposition of `Mellin` (the paper lines 857-879)

Statements only. Imports the top-level audit's frozen `MsTargets` (which imports `MsDefs`, namespace `ArcsMS`;
on the graph `MsDefs.lean` is n6 and `MsTargets.lean` is the file of n7 `Mstt`, n9 `Mellin`, n10 `MuKF`).
Closed `Prop` definitions only: no proofs, and no definition of a new object. Two of the `Prop`s,
`ScaleBody` and `ShortBody`, are bodies in the sense of `MsttBody`: named conclusions that the steps
pass between them. They are not nodes and are not meant to be proved alone.

Required intermediates of `Mstt` (no other internal step of `Mstt` or `MuKF` is frozen here):
* `PrimRed` (line 857, rearranged): `SWIK → MuPNT → ...`, sums of `μ χ` for every `χ` of modulus
 `q ≤ (log x)^A`.
* `LRight` (line 859): `|L(σ + iτ, χ)| ≤ 5 log(q (|τ| + 2))` for `σ ≥ 1`, `|τ| ≥ 1`; no input.
* `InvL` (line 861): `KhaleZF → FordHurwitz → ...`, `L ≠ 0` and `|1/L| ≤ C (log X)^{C1}` on
 `σ ≥ 1 - δ/4`, `11 ≤ |τ| ≤ 2X`.

The decomposition of `Mellin := MsttBody → MellinBody` (line 878; `L = log x`, `Z = exp(L^{1-κ})`):
* `Scale : MsttBody → ScaleBody`: lem:mstt at `X = H^{R1}`, `α = 1/R1`, `t ↦ -t`, with the range checks.
* `PartSum : ScaleBody → ShortBody`: partial summation in `ℓ^{1/2}`.
* `SmoothHarm`: `∑_{a ≤ D^{1/2}, P^+(a) ≤ Z} 1/a ≤ 2 L`.
* `Factor`: `μ R_Z = 1_{P^+(·) ≤ Z} * μ`.
* `Rankin`: `∑_{a > D^{1/2}, P^+(a) ≤ Z} 1/a ≤ C L exp(-c L^κ)`.
* `Assembly : ShortBody → SmoothHarm → Factor → Rankin → MellinBody`.
* `MellinPlan`: the conjunction of the six; `MellinPlan → Mellin` is modus ponens.
-/

namespace ArcsMSPlan

open ArcsMS Complex Finset

/-! ## Required intermediates of `Mstt` -/

/-- **PrimRed** (line 857, rearranged). From `SWIK` and `MuPNT`: for every `A > 0` one constant `C` with
`|∑_{n ≤ x} μ(n) χ(n)| ≤ C x (log x)^{-A}` for every real `x ≥ 2`, every modulus `1 ≤ q ≤ (log x)^A`
and every Dirichlet character `χ` mod `q`, primitive or not. (Line 857: `μχ = (μχ^*) * h` with
`h(m) = χ^*(m) 1_{m ∣ q^∞}`; conductor `1` is `MuPNT`, conductor `≥ 3` is `SWIK`, conductor `2` does not
occur.) One `A` serves as modulus exponent and as saving; this is equivalent to separate exponents.
At best: the range `|t| ≤ T_1` of lem:mstt, after partial summation in `ℓ^{-it}`. -/
def PrimRed : Prop :=
  SWIK → MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
        C * x * Real.log x ^ (-A)

/-- **LRight** (line 859). No input. For every `q ≥ 1` (`NeZero q`), every `χ` mod `q`, every `σ ≥ 1` and
every `|τ| ≥ 1`: `|L(σ + iτ, χ)| ≤ 5 log(q (|τ| + 2))`.
`DirichletCharacter.LFunction χ` is Mathlib's continuation `q^{-s} ∑_j χ(j) ζ(s, j/q)` (`ZMod.LFunction`).
It equals the Dirichlet series for `σ > 1` (`LFunction_eq_LSeries`) and is differentiable at every
`s ≠ 1`, and everywhere when `χ ≠ 1` (`differentiableAt_LFunction`). So at `σ = 1`, `τ ≠ 0` it is the
analytic continuation, the limit from `σ > 1`. Only the principal character `χ = 1` has a pole, at
`s = 1`, where Mathlib's value is junk; `|τ| ≥ 1` excludes it. The constant: line 859's partial summation
with `N = q(|τ| + 2)` gives `|L| ≤ log N + 7/2` for `σ > 1`, and `log N ≥ log 3`.
At best: the bound for `L` on `σ ≥ 1`, used in `InvL` (and in a Perron step). -/
def LRight : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ τ : ℝ), 1 ≤ σ → 1 ≤ |τ| →
    ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      5 * Real.log ((q : ℝ) * (|τ| + 2))

/-- **InvL** (line 861). From `KhaleZF` and `FordHurwitz`: for every `A > 0` constants `C1, C, X0` such
that for every `X ≥ X0`, every `q ≥ 1` (`NeZero q`) with `q ≤ (log X)^A`, every `χ` mod `q`, with
`δ = 1/(10.5 log(q + 2) + 61.5 (log 3X)^{2/3} (log log 3X)^{1/3})` exactly as at line 859, and every
`w = σ + iτ` with `σ ≥ 1 - δ/4` and `11 ≤ |τ| ≤ 2X`: `L(w, χ) ≠ 0` and `|1/L(w, χ)| ≤ C (log X)^{C1}`.
This is the paper's region, with no upper bound on `σ`: for `σ ≥ 1 + δ/4` the Euler product gives
`|1/L| ≤ ζ(σ) ≤ 1 + 4/δ`. `L(w, χ) ≠ 0` is stated because Lean's `0⁻¹ = 0` would make the bound alone
true at a zero. The paper's `C1` is absolute; here it may depend on `A`, which is all lem:mstt uses
(`T_1 = 𝓛^{A + C1 + 2}` with `A` fixed). At best: the bound for `1/L` on the contour of the Perron step,
range `T_1 < |t| ≤ X` of lem:mstt (lines 863-867). -/
def InvL : Prop :=
  KhaleZF → FordHurwitz → ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log X ^ A →
    ∀ δ : ℝ, δ = 1 / (10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
        Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)) →
    ∀ σ τ : ℝ, 1 - δ / 4 ≤ σ → 11 ≤ |τ| → |τ| ≤ 2 * X →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I) ≠ 0 ∧
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ C * Real.log X ^ C1

/-! ## Bodies passed between the steps of `Mellin` (not nodes) -/

/-- Body. Line 878: the sums of lem:mstt at the scale `H` of lem:mellin, in terms of `x`. For `δ, B, C,
A > 0` there are `K, x0` such that for `x ≥ x0`, `x^{δ/2} ≤ H ≤ 2x`, `1 ≤ q ≤ (log x)^B`, every `χ` mod `q`,
`|t| ≤ x^C` and reals `a, b` with `H ≤ a`, `b ≤ 2H`:
`|∑_{a ≤ ℓ ≤ b} μ(ℓ) χ(ℓ) ℓ^{-(1/2 + i(-t))}| ≤ K H^{1/2} (log x)^{-A}`. -/
def ScaleBody : Prop :=
  ∀ δ B C A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ H : ℝ, x ^ (δ / 2) ≤ H → H ≤ 2 * x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C → ∀ a b : ℝ, H ≤ a → b ≤ 2 * H →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
          (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ≤
        K * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A)

/-- Body. Line 878: the short sums `∑_{ℓ ∈ I'} μ(ℓ) χ(ℓ) ℓ^{it} ≪ H L^{-A}` for every interval
`I' ⊂ [H, 2H]` (the paper's `H L^{-A-1}` is the instance `A + 1`). For `δ, B, C, A > 0` there are `K, x0`
such that for `x ≥ x0`, `x^{δ/2} ≤ H ≤ 2x`, `1 ≤ q ≤ (log x)^B`, every `χ` mod `q`, `|t| ≤ x^C` and reals
`a, b` with `H ≤ a`, `b ≤ 2H`: `|∑_{a ≤ ℓ ≤ b} μ(ℓ) χ(ℓ) ℓ^{it}| ≤ K H (log x)^{-A}`. -/
def ShortBody : Prop :=
  ∀ δ B C A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ H : ℝ, x ^ (δ / 2) ≤ H → H ≤ 2 * x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C → ∀ a b : ℝ, H ≤ a → b ≤ 2 * H →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
          (l : ℂ) ^ ((t : ℂ) * I)‖ ≤
        K * H * Real.log x ^ (-A)

/-! ## Steps of `Mellin` (line 878) -/

/-- **Scale** (line 878, "Lemma mstt with `X = H^{R1}`, `α = 1/R1` and `t` replaced by `-t` covers
`|t| ≤ x^C`, and `log X ≍ L`"). With `R1 > max(1, 2(C+1)/δ)`: `α = 1/R1 ≤ 1`, `X^α = H`,
`log X = R1 log H ≥ (C+1) L`, so `X ≥ x^{C+1} ≥ |t|`, `q ≤ L^B ≤ (log X)^{A'}` and
`(log X)^{-A'} ≤ L^{-A}` for `A' = max(A, B)`. At best: one of the six conjuncts of `MellinPlan`. -/
def Scale : Prop := MsttBody → ScaleBody

/-- **PartSum** (line 878, "Partial summation in `ℓ^{1/2}` alone gives ..."): Abel summation against
`ℓ^{1/2} ≤ (2H)^{1/2}`, with `ScaleBody` applied to every initial segment `[a, u]`, `u ≤ b`.
At best: one of the six conjuncts of `MellinPlan`. -/
def PartSum : Prop := ScaleBody → ShortBody

/-- **SmoothHarm** (line 878, "`∑_{P^+(a) ≤ Z} 1/a ≪ L`", used only for `a ≤ D^{1/2}`). For every real
`Z`, every `x ≥ 3` and every `D ≤ 2x`: `∑_{1 ≤ a ≤ D^{1/2}, P^+(a) ≤ Z} 1/a ≤ 2 log x`, where
`P^+(a) ≤ Z` means every prime factor of `a` is at most `Z` (`a = 1` qualifies). The smoothness is not
needed: `1 + log √(2x) ≤ 2 log x` for `x ≥ 3`. At best: one of the six conjuncts of `MellinPlan`. -/
def SmoothHarm : Prop :=
  ∀ Z x D : ℝ, 3 ≤ x → D ≤ 2 * x →
    ∑ a ∈ (Icc 1 ⌊Real.sqrt D⌋₊).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z),
      (1 / ((a : ℕ) : ℝ)) ≤ 2 * Real.log x

/-- **Factor** (line 878, "`μ R_Z = μ * 1_{P^+(·) ≤ Z}`, as one checks on prime powers"), for every real
`Z` and every `n : ℕ`, written with Mathlib's Dirichlet convolution unfolded
(`ArithmeticFunction.mul_apply`: `(f * g) n = ∑_{(a, k) ∈ n.divisorsAntidiagonal} f a * g k`): the left
side is `(ArithmeticFunction.pmul μ R_Z) n`, the right side is `(s_Z * μ) n` with
`s_Z(a) = 1_{P^+(a) ≤ Z}` (every prime factor of `a` at most `Z`). The smooth factor `a` comes first, as in
the paper's next sentence. At `n = 0` both sides are `0`.
At best: one of the six conjuncts of `MellinPlan`. -/
def Factor : Prop :=
  ∀ (Z : ℝ) (n : ℕ), ((ArithmeticFunction.moebius n : ℤ) : ℝ) * RZ Z n =
    ∑ ak ∈ n.divisorsAntidiagonal,
      (if ∀ p ∈ ak.1.primeFactors, (p : ℝ) ≤ Z then (1 : ℝ) else 0) *
        ((ArithmeticFunction.moebius ak.2 : ℤ) : ℝ)

/-- **Rankin** (line 878, "Rankin's trick with exponent `1/log Z`"). For `0 < κ < 1` and `δ > 0` there are
`C`, `c > 0` and `x0` such that for every `x ≥ x0`, every `D ≥ x^δ` and every `N`:
`∑_{a ≤ N, a > D^{1/2}, P^+(a) ≤ Z} 1/a ≤ C (log x) exp(-c (log x)^κ)` with `Z = exp((log x)^{1-κ})`.
Partial sums for every `N` stand for the full sum, so the statement does not rest on summability.
(The exponent `1/log Z` gives `c = δ/2` with Mertens' product; any `c > 0` suffices here.)
At best: one of the six conjuncts of `MellinPlan`. -/
def Rankin : Prop :=
  ∀ κ δ : ℝ, 0 < κ → κ < 1 → 0 < δ → ∃ C c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
    ∀ D : ℝ, x ^ δ ≤ D → ∀ N : ℕ,
      ∑ a ∈ (Icc 1 N).filter (fun a : ℕ => Real.sqrt D < (a : ℝ) ∧
          ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ))),
        (1 / ((a : ℕ) : ℝ)) ≤ C * Real.log x * Real.exp (-(c * Real.log x ^ κ))

/-- **Assembly** (line 878, the rest): by `Factor` the sum of lem:mellin is
`∑_{P^+(a) ≤ Z} χ(a) a^{it} ∑_{a₀/a ≤ k ≤ b₀/a} μ(k) χ(k) k^{it}`; for `a ≤ D^{1/2}` apply `ShortBody`
(with `A + 1`) at `H = D/a ∈ [x^{δ/2}, 2x]` and sum with `SmoothHarm`; for `D^{1/2} < a ≤ 2D` bound the
inner sum by `D/a + 1 ≤ 3D/a` and sum with `Rankin`. At best: one of the six conjuncts of
`MellinPlan`. -/
def Assembly : Prop := ShortBody → SmoothHarm → Factor → Rankin → MellinBody

/-- **MellinPlan** (lines 870-879): the conjunction of the six steps. Closed last, from the six nodes by
`pg lean --uses`; then `Mellin` follows from it by modus ponens:
`fun hP hM => hP.2.2.2.2.2 (hP.2.1 (hP.1 hM)) hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1`.
At best: closes the target `Mellin` (one of three in the metric). -/
def MellinPlan : Prop := Scale ∧ PartSum ∧ SmoothHarm ∧ Factor ∧ Rankin ∧ Assembly

end ArcsMSPlan
