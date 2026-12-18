import MsCore

/-!
# Mellin: frozen statements of the analytic-core chain of Mstt n7 and MuKF n10

Closed `Prop` definitions only, no proofs. Imports the frozen `MsCore` (shared definitions, namespace `ArcsMSCore`),
hence `MsPlan`, `MsTargets`, `MsDefs`. Each `Prop` below is one node of the graph. The bodies are those of
route n43 (`MsCore716.lean`), unchanged; `AgreeZ` is merged into `ExactMu` and `HoloInvZ` into
`ShiftMu`. Paper lines: the paper 857 (`SmallT`), 859-867 (the rest), at `q = 1`, `t = 0` for MuKF.

Composition (proved in `Roots731.lean`):
* `Mstt` (n7) from `InvL` (n26), `SmallT`, `CoreMC`, `PartSumHalf`, `MsttAssembly` (modus ponens).
* `MuKF` (n10) from `InvL` (n26), `BoxZeta`, `MuCore`, `MuAssembly`.
* `CoreMC` is meant to be proved from `SmoothErrMC`, `ExactMC`, `RightLineMC`, `TruncG`, `ShiftG`, `HoloInvL`,
 `LeftBoundG`, `HorizBoundG`, `ParamsMS`; `MuCore` from `SmoothErrMC`, `ExactMu`, `RightLineZ`, `TruncG`, `ShiftMu`,
 `LeftBoundG`, `HorizBoundG`, `SplitMu`, `ParamsMu`; `ExactMC` from `MellinW`, `KernelDom`.
-/

namespace ArcsMSChain

open ArcsMS ArcsMSCore Complex Finset

/-! ## The chain for Mstt (range `T_1 < |t| ≤ X`) -/

/-- **C1** (smoothing error). -/
def SmoothErrMC : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t h y : ℝ), 0 < h → 0 < y →
    ‖pre χ t y - smo χ t h y‖ ≤ h * y + 1

/-- **C2** (Mellin transform of the cutoff; = zetasum n35). -/
def MellinW : Prop :=
  ∀ (h : ℝ) (s : ℂ), 0 < h → 0 < s.re → HasMellin (fun x : ℝ => ((wt h x : ℝ) : ℂ)) s (ker h s)

/-- **C3** (kernel domination; = zetasum n36). -/
def KernelDom : Prop :=
  ∀ h σ t : ℝ, 0 < h → h ≤ 1 → 3 / 4 ≤ σ → σ ≤ 2 →
    ‖ker h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 16 / (h * (1 + t ^ 2))

/-- **C4** (exact smoothed Perron identity for `μ χ n^{-it}`; proved in n37 as `Probe716.exact_mc` from C2, C3). -/
def ExactMC : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t α h y : ℝ),
    1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y →
      smo χ t h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ v : ℝ, FG (invL χ t) h y ((α : ℂ) + (v : ℂ) * I)

/-- **C5a** (the reciprocal on the right line, for EVERY height: continuity and the absolute-series bound). -/
def RightLineMC : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t α : ℝ), 1 < α →
    Continuous (fun v : ℝ => invL χ t ((α : ℂ) + (v : ℂ) * I)) ∧
    ∀ v : ℝ, ‖invL χ t ((α : ℂ) + (v : ℂ) * I)‖ ≤ 1 + 1 / (α - 1)

/-- **C5** (truncation of the line integral at height `T`; generic `G`). -/
def TruncG : Prop :=
  ∀ (G : ℂ → ℂ) (α h y T M : ℝ), 3 / 4 ≤ α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 < T →
    Continuous (fun v : ℝ => G ((α : ℂ) + (v : ℂ) * I)) →
    (∀ v : ℝ, ‖G ((α : ℂ) + (v : ℂ) * I)‖ ≤ M) →
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ v : ℝ, FG G h y ((α : ℂ) + (v : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vertG G α h y T‖ ≤ 32 * M * y ^ α / (h * T)

/-- **C6** (Cauchy on the closed rectangle `[σ₁, α] × [-T, T]`; generic `G`). -/
def ShiftG : Prop :=
  ∀ (G : ℂ → ℂ) (σ₁ α h y T : ℝ), 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 ≤ T →
    DifferentiableOn ℂ G (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) →
      vertG G α h y T = vertG G σ₁ h y T + I * horizG G σ₁ α h y T

/-- **C6a** (holomorphy of Mstt's reciprocal where `L ≠ 0`; n37 `holo_rect`). -/
def HoloInvL : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (R : Set ℂ),
    (∀ s ∈ R, (s + (t : ℂ) * I ≠ 1 ∨ χ ≠ 1) ∧
      DirichletCharacter.LFunction χ (s + (t : ℂ) * I) ≠ 0) →
    DifferentiableOn ℂ (invL χ t) R

/-- **C7** (the shifted vertical side; generic `G`). -/
def LeftBoundG : Prop :=
  ∀ (G : ℂ → ℂ) (σ h y T B : ℝ), 3 / 4 ≤ σ → σ ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 ≤ T →
    (∀ v : ℝ, -T ≤ v → v ≤ T → ‖G ((σ : ℂ) + (v : ℂ) * I)‖ ≤ B) →
      ‖vertG G σ h y T‖ ≤ 16 * Real.pi * B * y ^ σ / h

/-- **C8** (the two horizontal sides; generic `G`). -/
def HorizBoundG : Prop :=
  ∀ (G : ℂ → ℂ) (σ₁ α h y T B : ℝ), 3 / 4 ≤ σ₁ → σ₁ ≤ α → α ≤ 2 → 0 < h → h ≤ 1 → 1 ≤ y →
    (∀ x : ℝ, σ₁ ≤ x → x ≤ α →
      ‖G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B ∧ ‖G ((x : ℂ) + (T : ℂ) * I)‖ ≤ B) →
      ‖horizG G σ₁ α h y T‖ ≤ 32 * (α - σ₁) * B * y ^ α / (h * (1 + T ^ 2))

/-- **C9** (parameters and the final arithmetic; `C1, C ≥ 0` after `invLAt_pos`). -/
def ParamsMS : Prop :=
  ∀ A α0 C1 C : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ C1 → 0 ≤ C →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 →
      3 ≤ X ∧ 2 ≤ X ^ α0 ∧ 1 ≤ y ∧ 0 < hp A X ∧ hp A X ≤ 1 ∧ 0 < Tp A C1 X ∧ Tp A C1 X ≤ X ∧
      Tp A C1 X + 11 ≤ T1p A C1 X ∧ 1 < alp y ∧ alp y ≤ 2 ∧ 3 / 4 ≤ sig1 q X ∧ sig1 q X < 1 ∧
      err (hp A X) (Tp A C1 X) (alp y) (sig1 q X) (C * Real.log X ^ C1) y ≤
        K * y * Real.log X ^ (-A)

/-- **C10** (the core: prefix bounds for `T_1 < |t| ≤ X`). `C1` is the bound parameter of the hypothesis
`InvLAt A C1 C X0` and is reused in the cutoff `T1p A C1 X`. -/
def CoreMC : Prop :=
  ∀ A α0 C1 C X0 : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ C1 → 0 ≤ C → InvLAt A C1 C X0 →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ Real.log X ^ A → ∀ t : ℝ, T1p A C1 X < |t| → |t| ≤ X →
      ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 → ‖pre χ t y‖ ≤ K * y * Real.log X ^ (-A)

/-- **C11** (partial summation in `ℓ^{-1/2}`, closed integer interval `[⌈a⌉, ⌊b⌋]`). The left endpoint enters
through the prefix at `⌈a⌉ - 1 ≥ N - 1 ≥ N/2`; Abel's formula gives the factor `2√2 ≤ 3`. -/
def PartSumHalf : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t N K E : ℝ), 2 ≤ N → 0 ≤ K → 0 ≤ E →
    (∀ u : ℝ, N / 2 ≤ u → u ≤ 2 * N → ‖pre χ t u‖ ≤ K * u * E) →
    ∀ a b : ℝ, N ≤ a → b ≤ 2 * N →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
          (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 3 * K * N ^ (1 / 2 : ℝ) * E

/-- The line-857 half (outside unit; from `PrimRed` n24 by partial summation in `ℓ^{-it}`): prefix bounds
for `|t| ≤ (log X)^E`, for every fixed `E`. -/
def SmallT : Prop :=
  SWIK → MuPNT → ∀ A α0 E : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ E →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ A → ∀ t : ℝ, |t| ≤ Real.log X ^ E →
      ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 → ‖pre χ t y‖ ≤ K * y * Real.log X ^ (-A)

/-- **C12** (composition to Mstt): `E = 2A + max C1 0 + 2` in `SmallT` matches the cutoff of `CoreMC`. -/
def MsttAssembly : Prop :=
  ArcsMSPlan.InvL → SmallT → CoreMC → PartSumHalf → Mstt

/-! ## MuKF (`q = 1`, `t = 0`) -/

/-- **C4μ** (MuKF's exact identity with the updated reciprocal; from C4 and `AgreeZ`). -/
def ExactMu : Prop :=
  ∀ (χ : DirichletCharacter ℂ 1) (α h y : ℝ), 1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y →
    smo χ 0 h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, FG invZ h y ((α : ℂ) + (v : ℂ) * I)

/-- **C5μ** (right line for `invZ`). -/
def RightLineZ : Prop :=
  ∀ α : ℝ, 1 < α → Continuous (fun v : ℝ => invZ ((α : ℂ) + (v : ℂ) * I)) ∧
    ∀ v : ℝ, ‖invZ ((α : ℂ) + (v : ℂ) * I)‖ ≤ 1 + 1 / (α - 1)

/-- **C6μ** (MuKF's contour shift through `s = 1`; from C6 and C6μa). -/
def ShiftMu : Prop :=
  ∀ (σ₁ α h y T : ℝ), 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 ≤ T →
    (∀ s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T), s ≠ 1 → riemannZeta s ≠ 0) →
      vertG invZ α h y T = vertG invZ σ₁ h y T + I * horizG invZ σ₁ α h y T

/-- **BoxZeta**, exactly as proved in n40 (width `δ0 ∈ (0, 1/2]`, not shrunk), written with `invZ`. -/
def BoxZeta : Prop :=
  ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 / 2 ∧ ∃ C0 : ℝ, ∀ s : ℂ, 1 - δ0 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 11 →
    (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ C0

/-- **SplitMu** (the height split on MuKF's rectangle): `BoxZeta` for `|Im s| ≤ 11`, `InvLAt` at `q = 1` for
`11 ≤ |Im s| ≤ T ≤ 2X`. Output: `ζ ≠ 0` off `1` on the whole rectangle, and the bound `max C0 (C L^{C1})`. -/
def SplitMu : Prop :=
  ∀ A C1 C X0 δ0 C0 : ℝ, InvLAt A C1 C X0 →
    (∀ s : ℂ, 1 - δ0 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 11 →
      (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ C0) →
    ∀ X : ℝ, X0 ≤ X → 1 ≤ Real.log X ^ A → ∀ σ₁ α T : ℝ, 1 - δ0 ≤ σ₁ → 1 - dlt 1 X / 4 ≤ σ₁ →
      σ₁ ≤ α → α ≤ 2 → 0 ≤ T → T ≤ 2 * X →
      ∀ s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T),
        (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ max C0 (C * Real.log X ^ C1)

/-- **ParamsMu** (MuKF's parameters at `q = 1`, `y = X`; `B = max C0 (C L^{C1})`; `δ(X,1)/4 ≤ δ0`). -/
def ParamsMu : Prop :=
  ∀ A C1 C δ0 C0 : ℝ, 0 < A → 0 ≤ C1 → 0 ≤ C → 0 < δ0 → 0 ≤ C0 →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X →
      3 ≤ X ∧ 1 ≤ Real.log X ^ A ∧ 0 < hp A X ∧ hp A X ≤ 1 ∧ 0 < Tp A C1 X ∧ Tp A C1 X ≤ X ∧
      1 < alp X ∧ alp X ≤ 2 ∧ 3 / 4 ≤ sig1 1 X ∧ 1 - δ0 ≤ sig1 1 X ∧ sig1 1 X < 1 ∧
      err (hp A X) (Tp A C1 X) (alp X) (sig1 1 X) (max C0 (C * Real.log X ^ C1)) X ≤
        K * X * Real.log X ^ (-A)

/-- **MuCore**: the eventual bound for `∑_{n ≤ x} μ(n)`, consumed by `MuAssembly` as `(K, X1)`. -/
def MuCore : Prop :=
  ∀ A C1 C X0 : ℝ, 0 < A → 0 ≤ C1 → 0 ≤ C → InvLAt A C1 C X0 → BoxZeta →
    ∃ K X1 : ℝ, ∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ K * x * Real.log x ^ (-A)

/-- **MuAssembly**: from the eventual complex bound `(K, X1)` to `MuPNT`'s form at `A` (trivial bound below `X1`,
`C = max K ((log X1)^A)`-type constant; cast of the real sum). -/
def MuAssembly : Prop :=
  ∀ A K X1 : ℝ, 0 < A →
    (∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ K * x * Real.log x ^ (-A)) →
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)

end ArcsMSChain
