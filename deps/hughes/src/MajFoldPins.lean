import MajFoldDefs

/-!
# Pins of MajArcs, step 1 (the paper lines 889-892 and 1041-1081). Statements only; no proofs.

Imports the frozen `MajFoldDefs` (`ArcsFold.Engine.M1nu`, `cmpNu`, `ArcsFold.EngineEnd.Hnu`,
`ArcsFold.EngineHead.QMaj`) and through it `ArcsFoldPlan`, `ArcsFoldTargets`, `ArcsFoldDefs`
(`ArcsFold.ArcsAL.Mal`, `ArcsFold.EngineEnd.sig`, `Tup`, `aval`, `ArcsFold.Dirty.M1`, `dZ`, `Vb`, `Data`, `Kern`).
It does not import `ArcsFoldPins` of ArcRed: the fixture below (one band `{3, 5}`) has the same shape as
the fixture of its `BlValue`, written out here.

One definition, `ArcsFold.ArcsMJ.s0Part`, is not a `Prop`: `s_0` is not defined in `MajFoldDefs`, so it is fixed
here once, and the plan of this stage must import this file and use this definition. Every other declaration is a
closed `Prop` definition; none is assumed. `Pins` is their conjunction, one conjunct for each item of step 1 of the
stage goal, in its order; conjuncts marked (added) are not in that list.

Conventions. Measures are Lebesgue measure on `ℝ`, `MeasureTheory.volume`, read as a real number with `.real`
(as in `ArcMeas`). A Dirichlet character `χ : DirichletCharacter ℂ q` is a `MulChar (ZMod q) ℂ`; it is applied to a unit
`u : (ZMod q)ˣ` through `(u : ZMod q)` and to a natural through the cast `ℕ → ZMod q`. `e(x) = exp(2πix)`.
-/

namespace ArcsFold.ArcsMJ

/-- `s_0` of `m` for the modulus `q` (line 1041: `m = s_0 m_1` with `s_0 ∣ q^∞` and `(m_1, q) = 1`):
the largest divisor of `m` all of whose prime factors divide `q`, `∏_{p ∣ m, p ∣ q} p^{v_p(m)}`.
`s0Part q 0 = 1` (empty product, `Nat.primeFactors 0 = ∅`). The plan must use exactly this definition. -/
noncomputable def s0Part (q m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ∣ q), p ^ m.factorization p

end ArcsFold.ArcsMJ

namespace ArcsFold.MajFoldPins

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL ArcsFold.ArcsMJ

/-- Item 1 (line 889): `0 ∈ M_ν` for `L ≥ 1`, `A_0 ≥ 0`, `Y > 0` and every `ν`. -/
def ZeroMem : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), 1 ≤ L → 0 ≤ A0 → 0 < Y → (0 : ℝ) ∈ M1nu L A0 Y ν

/-- Item 2 (line 889): `M_ν ⊆ [0, 1)`. -/
def SubIco : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), M1nu L A0 Y ν ⊆ Set.Ico (0 : ℝ) 1

/-- Item 3 (line 889): on the diagonal `t = ν(a - b)`, for `ν ≠ 0`,
`H_ν(ν(a - b); a, b) = ψ_1(-((a - b)/Y)) · |M_ν|`, with `|M_ν|` the Lebesgue measure (`volume.real`). -/
def HnuDiag : Prop :=
  ∀ (k : Kern) (L A0 : ℝ) (ν : ℤ) (a b : ℕ), ν ≠ 0 →
    Hnu k L A0 ν (ν * ((a : ℤ) - (b : ℤ))) a b =
      ((k.ψ1 (-(((a : ℝ) - (b : ℝ)) / k.Y)) : ℝ) : ℂ) *
        (((MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu L A0 k.Y ν) : ℝ) : ℂ)

/-- Item 4 (line 892): `Q^{ξ,maj} = 0` when `α = 0`, and when some band has no prime (then `A_T = Tup X` is
empty). -/
def QMajZero : Prop :=
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (β : ℤ → ℂ),
    QMaj X k L A0 ν M N ξ (fun _ : ℤ => 0) β = 0) ∧
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    (∃ i : Fin X.K, ∀ p ∈ X.band i, ¬ p.Prime) → QMaj X k L A0 ν M N ξ α β = 0)

/-- Item 5 (line 1041): for `q = 6`, the `s_0` of `m = 20` is `4` and the `s_0` of `m = 35` is `1`. -/
def S0Values : Prop :=
  s0Part 6 20 = 4 ∧ s0Part 6 35 = 1

/-- Item 6 (line 1041): the character expansion of one explicit function on the units modulo `5`,
`f(u) = e(u/5)` (the phase of line 1041 with `q = 5`, `h = 1`, one variable), `u/5` read through the representative
`u.val ∈ {0, …, 4}`. There are `φ(5) = 4` characters; for every unit `u`, `f(u) = ∑_χ c_χ χ(u)` with
`c_χ = (1/4) ∑_{v unit} f(v) conj(χ(v))`; every `|c_χ| ≤ 1`; and `c_1 = -1/4` for the principal character
(Ramanujan's sum `c_5(1) = μ(5) = -1`). -/
def CharExp5 : Prop :=
  let f : ZMod 5 → ℂ := fun u => Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℂ) / 5))
  let c : DirichletCharacter ℂ 5 → ℂ := fun χ =>
    (1 / 4 : ℂ) * ∑ v : (ZMod 5)ˣ, f (v : ZMod 5) * (starRingEnd ℂ) (χ (v : ZMod 5))
  Fintype.card (DirichletCharacter ℂ 5) = 4 ∧
    (∀ u : (ZMod 5)ˣ, f (u : ZMod 5) = ∑ χ : DirichletCharacter ℂ 5, c χ * χ (u : ZMod 5)) ∧
    (∀ χ : DirichletCharacter ℂ 5, ‖c χ‖ ≤ 1) ∧
    c 1 = -1 / 4

/-- Item 7 (line 1057): `M_α^{(s_0)}` at `q = 1`, `s_0 = 1` is the plain normalized sum
`M^{-1} ∑_{1 ≤ n ≤ 2M} α_n n^{it}`, for the (only) character modulo `1`. -/
def MalPlain : Prop :=
  ∀ (M : ℝ) (χ : DirichletCharacter ℂ 1) (α : ℤ → ℂ) (t : ℝ),
    Mal M 1 1 χ α t =
      ((M : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, α (n : ℤ) * ((n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)

/-- Item 8 (line 892): one explicit value of `Q^{ξ,maj}`, on a small data set where exactly one summand of its sum
is not zero. One band `{3, 5}` (so `V = 1/3 + 1/5 = 8/15` and `A_T = {3, 5}`), `Y = 1`, `η(y) = y`,
`ψ_1 = 1_{u = 2}`, `L = 1`, `A_0 = 0` (then `M_ν = [0, 1)` and `∫_{M_ν} e(θ n) dθ = 1_{n = 0}`), `ν = 1`, `M = 2`,
`N = 1/2` (so `m, r ∈ [1, 4]` and `k = s = 1`), `ξ(3) = i` and `ξ(p) = 1` otherwise, `α_2 = 1`, `α_4 = 1 + i`,
`α_m = 0` otherwise, `β_1 = 1`, `β_n = 0` otherwise. The only summand that is not zero is `a = 3`, `b = 5`, `m = 2`,
`r = 4`, `k = s = 1`: there `t = bmk - ars = -2 = ν(a - b)` and `ψ_1(-(t/Y)/ν) = ψ_1(2) = 1`, and it equals
`ξ(3) conj(ξ(5)) η(3) η(5) α_2 conj(α_4) = i · 1 · 15 · 1 · (1 - i) = 15 + 15i`. So
`Q^{ξ,maj} = (15/8)^2 (15 + 15i) = (3375/64)(1 + i)`. The mirror term `a = 5`, `b = 3`, `m = 4`, `r = 2` has
`ψ_1(-2) = 0`, and the diagonal `a = b`, `m = r` has `ψ_1(0) = 0`. The value is not real, so it changes under each of
these misreadings: `conj` on `ξ(a)` instead of `ξ(b)` (value `-(3375/64)(1 + i)`), `conj` on `α_m` instead of `α_r`
(`(3375/64)(-1 + i)`), the opposite sign in the argument of `ψ_1` (`(3375/64)(1 - i)`), `t = amk - brs` (`0`). -/
def QMajValue : Prop :=
  ∀ (X : Data) (k : Kern), X.K = 1 → (∀ i : Fin X.K, X.band i = {3, 5}) →
    k.Y = 1 → k.η = (fun y : ℝ => y) → k.ψ1 = (fun u : ℝ => if u = 2 then 1 else 0) →
    QMaj X k 1 0 1 2 (1 / 2) (fun p : ℕ => if p = 3 then Complex.I else 1)
      (fun m : ℤ => if m = 2 then 1 else if m = 4 then 1 + Complex.I else 0)
      (fun n : ℤ => if n = 1 then 1 else 0) = 3375 / 64 * (1 + Complex.I)

/-- (added) The data of `QMajValue` exist, so `QMajValue` is not vacuous. -/
def QMajFixture : Prop :=
  (∃ X : Data, X.K = 1 ∧ ∀ i : Fin X.K, X.band i = {3, 5}) ∧
    ∃ k : Kern, k.Y = 1 ∧ k.η = (fun y : ℝ => y) ∧ k.ψ1 = (fun u : ℝ => if u = 2 then 1 else 0)

/-- (added, line 889) The role of `ν` and of the half-width `2 L^{A_0}/Y`: at `L = 1`, `A_0 = 0` (one denominator,
`kk = 1`) and `Y = 100` (half-width `1/50`), `1/2 ∉ M_ν` for `ν = 1`, but `1/2 ∈ M_ν` for `ν = 2`
(since `-2 · 1/2 ≡ 0`). -/
def M1nuNu : Prop :=
  (1 / 2 : ℝ) ∉ M1nu 1 0 100 1 ∧ (1 / 2 : ℝ) ∈ M1nu 1 0 100 2

/-- (added, line 889) At `L = 1`, `A_0 = 0`, `Y = 1` the arcs cover the circle: for every `ν`, `M_ν = [0, 1)`, of
measure `1`, and `∫_{M_ν} e(θ n) dθ = 1_{n = 0}`. -/
def M1nuFull : Prop :=
  ∀ ν : ℤ, M1nu 1 0 1 ν = Set.Ico (0 : ℝ) 1 ∧
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu 1 0 1 ν) = 1 ∧
    ∀ n : ℤ, cmpNu 1 0 1 ν n = if n = 0 then 1 else 0

/-- (added, line 889) One exact measure: at `L = 1`, `A_0 = 0`, `Y = 100`, `ν = 1`,
`M_ν = [0, 1/50] ∪ [49/50, 1)`, of measure `1/25 = 4 L^{3A_0}/Y`, so the bound `ArcMeas` holds there with equality. -/
def M1nuMeas : Prop :=
  M1nu 1 0 100 1 = Set.Icc (0 : ℝ) (1 / 50) ∪ Set.Ico (49 / 50 : ℝ) 1 ∧
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu 1 0 100 1) = 1 / 25

/-- (added, line 1041) More values of `s_0`: for `q = 6`, `s_0(72) = 72`, `s_0(1) = 1` and `s_0(0) = 1` (empty
product); for `q = 1`, `s_0(20) = 1`; for `q = 12`, `s_0(20) = 4` (only the primes of `q` matter). -/
def S0More : Prop :=
  s0Part 6 72 = 72 ∧ s0Part 6 1 = 1 ∧ s0Part 6 0 = 1 ∧ s0Part 1 20 = 1 ∧ s0Part 12 20 = 4

/-- (added, line 1041) The split `m = s_0 m_1` at `m = 20`, `q = 6`: `s = 4` is the only natural that divides `20`,
has all its prime factors dividing `6`, and leaves `20/s` prime to `6`. The filter of `Mal`
(`s ∣ m ∧ (m/s, q) = 1`) alone also holds at `s = 20`, whose prime `5` does not divide `6`, and fails at `s = 2`: so the
condition on the primes of `s_0` (a hypothesis of `ArcIntBody`) is what makes `s_0` unique. -/
def S0Unique20 : Prop :=
  (∀ s : ℕ, (s ∣ 20 ∧ (∀ p ∈ s.primeFactors, p ∣ 6) ∧ Nat.Coprime (20 / s) 6) ↔ s = 4) ∧
    (20 ∣ 20 ∧ Nat.Coprime (20 / 20) 6) ∧ ¬ (2 ∣ 20 ∧ Nat.Coprime (20 / 2) 6)

/-- The pins of step 1: items 1-8 of the stage goal in order, then the added ones. -/
def Pins : Prop :=
  ZeroMem ∧ SubIco ∧ HnuDiag ∧ QMajZero ∧ S0Values ∧ CharExp5 ∧ MalPlain ∧ QMajValue ∧
    QMajFixture ∧ M1nuNu ∧ M1nuFull ∧ M1nuMeas ∧ S0More ∧ S0Unique20

end ArcsFold.MajFoldPins
