import ZsPlan

/-!
# The internal route of `Z` (lem:zetasum, the paper lines 1090-1098), frozen as separate statements

Statements only: every `def` below of type `Prop` is a closed statement, and nothing is proved in this file.
Paper: *Two-point Chowla and multiplicative functions at shifted primes*.
Imports `ZsPlan` (n29; `Small` n13, `ZetaRight` n14), hence `ZsTargets` (`ArcsZS.Z`, n8) and `ZsDefs` (`FordZeta`,
`ZAt`, n7).

The route is the smoothed one of n2/n21 (recommended by n21 and by n4), on a finite rectangle. For `y > 0`, real `u`:
* `pre y u = ∑_{1 ≤ n ≤ y} n^{iu}` (the prefix sum), `smo h y u = ∑_n n^{iu} w_h(n/y)` (the smoothed sum),
 `w_h` the continuous cutoff (`1` on `(0,1]`, linear down to `0` on `[1, 1+h]`, `0` beyond), and
 `W_h(s) = ((1+h)^{s+1} - 1)/(h s (s+1))` its Mellin transform (`ker`).
* `F(s) = ζ(s - iu) y^s W_h(s)`; `vert σ = ∫_{-T}^{T} F(σ + it) dt`; `horiz` = the two horizontal sides.
* Line 1093 (Perron, here smoothed): `pre ≈ smo = (1/2π) ∫_ℝ F(α + it) dt ≈ (1/2π) vert α`.
* Line 1096 (move the line to `Re s = 1 - δ₁`, no pole crossed): `vert α = vert σ₁ + i · horiz`.
* Line 1097 (Ford for `Re s ≤ 1`, `ZetaRight` for `Re s ≥ 1`): `‖ζ(s - iu)‖ ≤ zbd η u` on the rectangle.
* Line 1098 (the sum is `≪ N^{1-δ₁/4} L²`): `Params`, the arithmetic, with `η = 1/(400 (C0/δ + 1)²)`, `h = N^{-η/4}`,
 `T = N^η`, `α = 1 + η/4`, `σ₁ = 1 - η` and saving `c = η/8`.
* Lines 1092-1093 (conjugation, `u ≤ N^{1/3}`, intervals): `Assembly`.

How they compose (each arrow is a proof assuming exactly the named statements, `pg lean --uses`):
* `MellinW ∧ KernelDom → ExactSmoothed`; `KernelDom → Truncation`; `KernelDom → LeftBound`; `KernelDom → HorizBound`;
 `FordUniform (n18) → ZetaContour`.
* `SmoothErr ∧ ExactSmoothed ∧ Truncation ∧ Shift ∧ LeftBound ∧ HorizBound ∧ ZetaContour ∧ Params → LargeU`.
* `Small ∧ ZetaRight ∧ LargeU ∧ Assembly → ArcsZS.Z` (the root, n8).
-/

namespace ArcsZSRoute

open ArcsZS ArcsZSPlan Complex

/-- The cutoff `w_h(x)`: `0` for `x ≤ 0`, else `(max(1+h-x, 0) - max(1-x, 0))/h`; for `h > 0` it is `1` on `(0, 1]`,
`(1+h-x)/h` on `[1, 1+h]` and `0` on `[1+h, ∞)`. -/
noncomputable def wt (h x : ℝ) : ℝ :=
  if 0 < x then (max (1 + h - x) 0 - max (1 - x) 0) / h else 0

/-- `W_h(s) = ((1+h)^{s+1} - 1) / (h s (s+1))`, the Mellin transform of `w_h` for `Re s > 0`. -/
noncomputable def ker (h : ℝ) (s : ℂ) : ℂ :=
  (((1 + h : ℝ) : ℂ) ^ (s + 1) - 1) / ((h : ℂ) * s * (s + 1))

/-- The prefix sum `∑_{1 ≤ n ≤ y} n^{iu}`. -/
noncomputable def pre (y u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℂ) ^ ((u : ℂ) * I)

/-- The smoothed sum `∑_{1 ≤ n ≤ (1+h) y} n^{iu} w_h(n/y)`. -/
noncomputable def smo (h y u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊(1 + h) * y⌋₊, (n : ℂ) ^ ((u : ℂ) * I) * ((wt h ((n : ℝ) / y) : ℝ) : ℂ)

/-- The integrand `F(s) = ζ(s - iu) y^s W_h(s)`. -/
noncomputable def F (h y u : ℝ) (s : ℂ) : ℂ :=
  riemannZeta (s - (u : ℂ) * I) * (y : ℂ) ^ s * ker h s

/-- The vertical side `∫_{-T}^{T} F(σ + it) dt`. -/
noncomputable def vert (σ h y u T : ℝ) : ℂ :=
  ∫ t in -T..T, F h y u ((σ : ℂ) + (t : ℂ) * I)

/-- The horizontal sides `∫_{σ₁}^{α} F(x - iT) dx - ∫_{σ₁}^{α} F(x + iT) dx`, in the form of Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with corners `σ₁ - iT` and `α + iT`. -/
noncomputable def horiz (σ₁ α h y u T : ℝ) : ℂ :=
  (∫ x in σ₁..α, F h y u ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) - ∫ x in σ₁..α, F h y u ((x : ℂ) + (T : ℂ) * I)

/-- `η(δ, C0) = 1/(400 (C0/δ + 1)²)`: the paper's `δ₁` (line 1094), chosen so that `4.45 η^{3/2} C0/δ < η/4`. -/
noncomputable def eta (δ C0 : ℝ) : ℝ := 1 / (400 * (C0 / δ + 1) ^ 2)

/-- The smoothing length `h = N^{-η/4}`. -/
noncomputable def hp (η N : ℝ) : ℝ := N ^ (-(η / 4))

/-- The height `T = N^η` (the paper's `T = N^{3δ₁/4}`; here `N^η` is what the smoothed budget needs). -/
noncomputable def Tp (η N : ℝ) : ℝ := N ^ η

/-- The bound for `ζ(s - iu)` on the rectangle (line 1097): `82 (2u)^{4.45 η^{3/2}} log(2u + 2)`. -/
noncomputable def zbd (η u : ℝ) : ℝ := 82 * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) * Real.log (2 * u + 2)

/-- The total error of the large-`u` case, with `h = hp η N`, `T = Tp η N`, `α = 1 + η/4`, `σ₁ = 1 - η`:
`(h y + 1) + 32 (1 + 1/(α - 1)) y^α/(h T) + (1/2π) (16 π zbd y^{σ₁}/h + 32 (α - σ₁) zbd y^α/(h (1 + T²)))`
(smoothing, truncation, left side, horizontal sides). -/
noncomputable def err (η N u y : ℝ) : ℝ :=
  (hp η N * y + 1) + 32 * (1 + 1 / ((1 + η / 4) - 1)) * y ^ (1 + η / 4) / (hp η N * Tp η N) +
    1 / (2 * Real.pi) *
      (16 * Real.pi * zbd η u * y ^ (1 - η) / hp η N +
        32 * ((1 + η / 4) - (1 - η)) * zbd η u * y ^ (1 + η / 4) / (hp η N * (1 + Tp η N ^ 2)))

/-- **SmoothErr** (line 1093; the cutoff replaces the sharp sum). For `h > 0`, `y > 0` and every real `u`:
`‖pre y u - smo h y u‖ ≤ h y + 1`. (They differ only at the integers `n ∈ (y, (1+h) y]`, each weighted by
`|w_h| ≤ 1`, and there are at most `h y + 1` of them. `h ≤ 1` is not needed here.) -/
def SmoothErr : Prop :=
  ∀ h y u : ℝ, 0 < h → 0 < y → ‖pre y u - smo h y u‖ ≤ h * y + 1

/-- **MellinW** (line 1093; the transform of the cutoff). For `h > 0` and `Re s > 0`, the Mellin transform of `w_h`
converges and equals `W_h(s)`. -/
def MellinW : Prop :=
  ∀ (h : ℝ) (s : ℂ), 0 < h → 0 < s.re → HasMellin (fun x : ℝ => ((wt h x : ℝ) : ℂ)) s (ker h s)

/-- **KernelDom** (line 1093; domination of the kernel). For `0 < h ≤ 1`, `3/4 ≤ σ ≤ 2` and real `t`:
`‖W_h(σ + it)‖ ≤ 16 / (h (1 + t²))`. (Numerator `≤ 2³ + 1 = 9`, denominator `≥ h (σ² + t²) ≥ (9/16) h (1 + t²)`.) -/
def KernelDom : Prop :=
  ∀ h σ t : ℝ, 0 < h → h ≤ 1 → 3 / 4 ≤ σ → σ ≤ 2 →
    ‖ker h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 16 / (h * (1 + t ^ 2))

/-- **ExactSmoothed** (line 1093; the exact smoothed Perron formula: Mellin inversion of `w_h` at `n/y` and the
interchange of `∑_{n ≥ 1}` with `∫_ℝ`). For `1 < α ≤ 2`, `0 < h ≤ 1`, `y > 0` and every real `u`:
`smo h y u = (1/2π) ∫_ℝ ζ(α + it - iu) y^{α+it} W_h(α + it) dt`. (`α ≤ 2` only matches `KernelDom`.) -/
def ExactSmoothed : Prop :=
  ∀ α h y u : ℝ, 1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y →
    smo h y u = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F h y u ((α : ℂ) + (t : ℂ) * I)

/-- **Truncation** (line 1093; cutting the line at height `T`). For `1 < α ≤ 2`, `0 < h ≤ 1`, `y > 0`, `T > 0` and
every real `u`: `‖(1/2π) ∫_ℝ F(α + it) dt - (1/2π) ∫_{-T}^{T} F(α + it) dt‖ ≤ 32 (1 + 1/(α - 1)) y^α / (h T)`.
(`‖ζ(α + iτ)‖ ≤ ζ(α) ≤ 1 + 1/(α-1)` for every real `τ`, `KernelDom`, and `∫_{|t| > T} t^{-2} dt = 2/T`.) -/
def Truncation : Prop :=
  ∀ α h y u T : ℝ, 1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 < T →
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u ((α : ℂ) + (t : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert α h y u T‖ ≤ 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T)

/-- **Shift** (line 1096; "move the line to `Re s = 1 - δ₁`. No pole is crossed, since `|Im(s - iu)| ≥ u/2`").
For `0 < σ₁ ≤ α`, `h > 0`, `y > 0` and `0 < T < u`: `vert α = vert σ₁ + i · horiz σ₁ α`. (Cauchy on the closed
rectangle `[σ₁, α] × [-T, T]`: the pole `1 + iu` of `ζ(s - iu)` has `Im = u > T`, the poles `0, -1` of `W_h` have
`Re ≤ 0 < σ₁`.) -/
def Shift : Prop :=
  ∀ σ₁ α h y u T : ℝ, 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 < T → T < u →
    vert α h y u T = vert σ₁ h y u T + I * horiz σ₁ α h y u T

/-- **LeftBound** (lines 1097-1098; the shifted vertical side). For `3/4 ≤ σ ≤ 2`, `0 < h ≤ 1`, `y > 0`, `T ≥ 0`, and
`B` bounding `‖ζ(σ + i(t - u))‖` for `|t| ≤ T`: `‖vert σ‖ ≤ 16 π B y^σ / h` (`KernelDom` and `∫_ℝ dt/(1+t²) = π`). -/
def LeftBound : Prop :=
  ∀ σ h y u T B : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 ≤ T →
    (∀ t : ℝ, -T ≤ t → t ≤ T → ‖riemannZeta ((σ : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ B) →
    ‖vert σ h y u T‖ ≤ 16 * Real.pi * B * y ^ σ / h

/-- **HorizBound** (lines 1097-1098; the horizontal sides). For `3/4 ≤ σ₁ ≤ α ≤ 2`, `0 < h ≤ 1`, `y ≥ 1`, and `B`
bounding `‖ζ(x + i(±T - u))‖` for `σ₁ ≤ x ≤ α`: `‖horiz σ₁ α‖ ≤ 32 (α - σ₁) B y^α / (h (1 + T²))`. -/
def HorizBound : Prop :=
  ∀ σ₁ α h y u T B : ℝ, 3 / 4 ≤ σ₁ → σ₁ ≤ α → α ≤ 2 → 0 < h → h ≤ 1 → 1 ≤ y →
    (∀ x : ℝ, σ₁ ≤ x → x ≤ α →
      ‖riemannZeta ((x : ℂ) + ((-T - u : ℝ) : ℂ) * I)‖ ≤ B ∧
        ‖riemannZeta ((x : ℂ) + ((T - u : ℝ) : ℂ) * I)‖ ≤ B) →
    ‖horiz σ₁ α h y u T‖ ≤ 32 * (α - σ₁) * B * y ^ α / (h * (1 + T ^ 2))

/-- **ZetaContour** (line 1097; "by [Ford, Theorem 1] for `Re s ≤ 1`, and the elementary bound ... for `σ ≥ 1`").
From `FordZeta` and `ZetaRight`: for `0 ≤ η ≤ 1/2`, `σ ≥ 1 - η` and `3 ≤ |τ| ≤ 2u`:
`‖ζ(σ + iτ)‖ ≤ zbd η u = 82 (2u)^{4.45 η^{3/2}} log(2u + 2)`. (For `σ ≤ 1` from `FordUniform` (n18) and monotonicity in
`|τ|`; for `σ ≥ 1` from `ZetaRight`, as `(2u)^{4.45 η^{3/2}} ≥ 1`.) -/
def ZetaContour : Prop :=
  FordZeta → ZetaRight → ∀ η u σ τ : ℝ, 0 ≤ η → η ≤ 1 / 2 → 1 - η ≤ σ → 3 ≤ |τ| → |τ| ≤ 2 * u →
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ zbd η u

/-- **Params** (lines 1094-1098; the choice of `δ₁` and the final arithmetic). For `δ, C0 > 0`, `η = eta δ C0`
satisfies `0 < η ≤ 1/400`, and there are `C, x0` such that for `x ≥ x0`, `N ≥ x^δ`, `N^{1/3} < u ≤ x^{C0}` and
`1 ≤ y ≤ 2N`: `1 ≤ N`, `0 < h ≤ 1`, `0 < T`, `3 + T ≤ u` and `err η N u y ≤ C N^{1 - η/8}`
(`h = hp η N`, `T = Tp η N`). -/
def Params : Prop :=
  ∀ δ C0 : ℝ, 0 < δ → 0 < C0 →
    0 < eta δ C0 ∧ eta δ C0 ≤ 1 / 400 ∧
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ N u y : ℝ, x ^ δ ≤ N → N ^ (1 / 3 : ℝ) < u → u ≤ x ^ C0 →
      1 ≤ y → y ≤ 2 * N →
      1 ≤ N ∧ 0 < hp (eta δ C0) N ∧ hp (eta δ C0) N ≤ 1 ∧ 0 < Tp (eta δ C0) N ∧
        3 + Tp (eta δ C0) N ≤ u ∧ err (eta δ C0) N u y ≤ C * N ^ (1 - eta δ C0 / 8)

/-- **LargeU** (lines 1093-1098; the large-`u` case of `ZAt`, for prefix sums). From `FordZeta` and `ZetaRight`: for
`δ, C0 > 0` there are `C, x0` such that for `x ≥ x0`, `N ≥ x^δ`, `N^{1/3} < u ≤ x^{C0}` and `1 ≤ y ≤ 2N`:
`‖∑_{1 ≤ n ≤ y} n^{iu}‖ ≤ C N^{1 - η/8}` with `η = eta δ C0`. -/
def LargeU : Prop :=
  FordZeta → ZetaRight → ∀ δ C0 : ℝ, 0 < δ → 0 < C0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ N u y : ℝ, x ^ δ ≤ N → N ^ (1 / 3 : ℝ) < u → u ≤ x ^ C0 →
      1 ≤ y → y ≤ 2 * N → ‖pre y u‖ ≤ C * N ^ (1 - eta δ C0 / 8)

/-- **Assembly** (lines 1092-1093: "by conjugation take `u > 0`. If `u ≤ N^{1/3}`, comparison with the integral
gives ... `≪ N/u`"; intervals as differences of prefixes; empty intervals). From `Small` (n13) and a prefix bound
`‖pre y u‖ ≤ C N^{1-c}` on the large-`u` range: `ZAt δ C0 c C' x0'` for some `C', x0'` (same `c`). -/
def Assembly : Prop :=
  Small → ∀ δ C0 c C x0 : ℝ, 0 < δ → 0 < C0 → 0 < c →
    (∀ x : ℝ, x0 ≤ x → ∀ N u y : ℝ, x ^ δ ≤ N → N ^ (1 / 3 : ℝ) < u → u ≤ x ^ C0 →
      1 ≤ y → y ≤ 2 * N → ‖pre y u‖ ≤ C * N ^ (1 - c)) →
    ∃ C' x0' : ℝ, ZAt δ C0 c C' x0'

end ArcsZSRoute
