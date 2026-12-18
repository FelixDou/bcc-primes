import MsCore

/-!
# Mellin: frozen decomposition of InvL n26 (the paper lines 859-861)

Closed `Prop` definitions only, no proofs. Imports the frozen `MsCore` (namespace `ArcsMSCore`: `dlt`, `Hq`), hence
`MsPlan` (where `InvL` is frozen), `MsTargets`, `MsDefs`. Each `Prop` is one node. The route is the
verified written proof n35, sections 3-8:

* `ZeroFreeKF` (line 859, "By [Khale] ... L(w,χ) ≠ 0 for σ ≥ 1 - δ, 10 ≤ |τ| ≤ 3X; for q ≤ 2 apply it to the principal
 character modulo 3"): n35 section 5.
* `UpperL` (line 859, "In this region L(w,χ) ≪ 𝓛^2", via LRight n25 for σ ≥ 1, FordHurwitz with conjugation n39 for
 σ ≤ 1): n35 (12), `|L| ≤ 400 H`.
* `FarRight` (line 861, "the Euler product for σ ≥ 1 + δ/4", and the centre bound): n35 (3).
* `BCcentre` (line 861, "By the Borel-Carathéodory theorem"): Mathlib's `Complex.borelCaratheodory_zero` moved to a
 general centre `c`.
* `LogBranch` (line 861, "log L(w,χ) is analytic on the disc"): a holomorphic logarithm on a disc where `f ≠ 0`.
* `DiscInv`: the disc step of line 861 for a general `f` (n35 sections 6-7, with `M + 1` in place of `M` in
 Borel-Carathéodory, hence the factor `8 ≥ e^2`). Meant to be proved from `LogBranch` and `BCcentre`.
* `ParamsInvL`: the arithmetic of `δ`, `H`, `U = 400 H`, `Z = 1 + 4/δ` (n35 (4), (19)).
* `InvLAssembly`: `ZeroFreeKF → UpperL → FarRight → DiscInv → ParamsInvL → InvL` (the case split `σ ≥ 1 + δ/4` /
 `σ < 1 + δ/4`, the disc `|w - w0| < 5δ/4` with `w0 = 1 + δ/4 + iτ`, `R = δ`, and `|w - w0| ≤ δ/2`).

`InvL` (n26) then follows from the six pieces `ZeroFreeKF`, `UpperL`, `FarRight`, `DiscInv`, `ParamsInvL`,
`InvLAssembly` by modus ponens (`Roots731.lean`).
-/

namespace ArcsMSInvL

open ArcsMS ArcsMSCore Complex

/-- **ZeroFreeKF** (line 859). From `KhaleZF`: for every `X`, every `q ≥ 1`, every `χ` mod `q` and every `s` with
`Re s ≥ 1 - δ` (`δ = dlt q X`) and `10 ≤ |Im s| ≤ 3X`: `L(s, χ) ≠ 0`. For `q ≥ 3` this is `KhaleZF` at height
`Im s` (its denominator is at most `1/δ`); for `q ≤ 2` it is `KhaleZF` for the principal character mod 3 and
`L(s, χ₀ mod 3) = (1 - 3^{-s}) ζ(s)`, `L(s, χ mod 2) = (1 - 2^{-s}) ζ(s)`, `L(s, χ mod 1) = ζ(s)`. -/
def ZeroFreeKF : Prop :=
  KhaleZF → ∀ (X : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 - dlt q X ≤ s.re → 10 ≤ |s.im| → |s.im| ≤ 3 * X →
      DirichletCharacter.LFunction χ s ≠ 0

/-- **UpperL** (line 859). From `FordHurwitz`: for every `X ≥ 8`, every `q ≥ 1`, every `χ` mod `q` and every `s` with
`Re s ≥ 1 - δ` and `10 ≤ |Im s| ≤ 3X`: `|L(s, χ)| ≤ 400 (log(q+2) + log 3X)`. For `Re s ≥ 1` this is `LRight` (n25);
for `Re s ≤ 1` it is `L = q^{-s} ∑_j χ(j) ζ(s, j/q)` with `FordHurwitz` (conjugated for `Im s < 0`, n39). -/
def UpperL : Prop :=
  FordHurwitz → ∀ X : ℝ, 8 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 - dlt q X ≤ s.re → 10 ≤ |s.im| → |s.im| ≤ 3 * X →
      ‖DirichletCharacter.LFunction χ s‖ ≤ 400 * Hq q X

/-- **FarRight** (line 861). No input. For every `q ≥ 1`, every `χ` mod `q` and every `s` with `Re s > 1`:
`L(s, χ) ≠ 0` and `|1/L(s, χ)| ≤ 1 + 1/(Re s - 1)` (the series of `μχ` is dominated by `ζ(Re s)`). -/
def FarRight : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    DirichletCharacter.LFunction χ s ≠ 0 ∧
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)

/-- **BCcentre** (line 861). Borel-Carathéodory at a general centre `c` (Mathlib's `Complex.borelCaratheodory_zero`
is at `0`): `f` holomorphic on the open disc `|z - c| < R`, `Re f ≤ M` there with `M > 0`, `f c = 0` give
`|f z| ≤ 2 M |z - c| / (R - |z - c|)` on that disc. -/
def BCcentre : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → 0 < M →
    DifferentiableOn ℂ f (Metric.ball c R) → (∀ z ∈ Metric.ball c R, (f z).re ≤ M) → f c = 0 →
    ∀ z ∈ Metric.ball c R, ‖f z‖ ≤ 2 * M * ‖z - c‖ / (R - ‖z - c‖)

/-- **LogBranch** (line 861). A holomorphic logarithm on an open disc where `f` is holomorphic and does not
vanish: `g` holomorphic there with `exp ∘ g = f` there (a primitive of `f'/f`, Mathlib's
`DifferentiableOn.isExactOn_ball`, normalized at the centre). -/
def LogBranch : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (Metric.ball c R) →
    (∀ z ∈ Metric.ball c R, f z ≠ 0) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (g z) = f z

/-- **DiscInv** (line 861, n35 sections 6-7, for a general `f`). If `f` is holomorphic and non-zero on the open disc
`|z - c| < R'` with `0 < R < R'`, `|f| ≤ U` on the closed disc `|z - c| ≤ R`, and `|1/f(c)| ≤ Z`, then
`|1/f(z)| ≤ 8 U^2 Z^3` for `|z - c| ≤ R/2`. (Borel-Carathéodory for `g - g(c)`, `exp g = f`, with
`M = log U - log|f(c)| + 1`, radius `R` and `|z - c| ≤ R/2`, gives `|1/f(z)| ≤ e^2 U^2 |f(c)|^{-3}`.) -/
def DiscInv : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (R R' U Z : ℝ), 0 < R → R < R' →
    DifferentiableOn ℂ f (Metric.ball c R') → (∀ z ∈ Metric.ball c R', f z ≠ 0) →
    (∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ U) → ‖(f c)⁻¹‖ ≤ Z →
    ∀ z ∈ Metric.closedBall c (R / 2), ‖(f z)⁻¹‖ ≤ 8 * U ^ 2 * Z ^ 3

/-- **ParamsInvL** (n35 (4), (19)). For every `A > 0` there are `C1, C` and `X0 ≥ 8` such that for `X ≥ X0` and
`1 ≤ q ≤ (log X)^A`, with `δ = dlt q X` and `H = Hq q X`: `0 < δ ≤ 1/10`, `8 (400 H)^2 (1 + 4/δ)^3 ≤ C (log X)^{C1}`
and `1 + 4/δ ≤ C (log X)^{C1}`. (n35: `1/δ ≤ (123/2) H`, `1 + 4/δ ≤ 247 H`, `H ≤ (A+3) log X`; `C1 = 5`.) -/
def ParamsInvL : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, 8 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log X ^ A →
      0 < dlt q X ∧ dlt q X ≤ 1 / 10 ∧
      8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 ≤ C * Real.log X ^ C1 ∧
      1 + 4 / dlt q X ≤ C * Real.log X ^ C1

/-- **InvLAssembly** (line 861). The pieces give frozen `InvL` (n26). For `σ ≥ 1 + δ/4`: `FarRight`. For
`1 - δ/4 ≤ σ < 1 + δ/4`: `DiscInv` with `f = L(·, χ)`, `c = 1 + δ/4 + iτ`, `R = δ`, `R' = 5δ/4`, `U = 400 H`,
`Z = 1 + 4/δ`; the disc `|w - c| < 5δ/4` lies in `Re w > 1 - δ`, `10 < |Im w| < 3X` (`ZeroFreeKF`, and Mathlib's
`differentiableAt_LFunction` off `w = 1`), the closed disc of radius `δ` in the region of `UpperL`, the centre
bound is `FarRight` at `Re c = 1 + δ/4`, and `|σ + iτ - c| ≤ δ/2`. -/
def InvLAssembly : Prop :=
  ZeroFreeKF → UpperL → FarRight → DiscInv → ParamsInvL → ArcsMSPlan.InvL

end ArcsMSInvL
