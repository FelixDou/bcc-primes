import HeadDefs

/-!
# Decomposition of H (Headline; the paper lines 881-902, 947, 1029-1037). Statements only.

Imports the frozen `HeadDefs` by name and defines nothing that `HeadDefs`/`EndDefs` define. Every
statement is a closed `def ... : Prop`; no proofs. `τ(n)` is `(Nat.divisors n).card`.

Explicit leaves (no `x0`; testable on finite instances):
* `Tau2` (lines 894, 947): `∑_{n ≤ T} τ(n)^2 ≤ T (1 + log T)^3` (constant 1).
* `Tau1` (line 887): `∑_{h ≤ H} τ(lh - ν)^2 ≤ 4 (H + (lH + |ν|)^{3/4}) (1 + log(lH + |ν|))^3` for
 `(l, ν) = 1`. The goal's form with `(lH)^{3/4}` in place of `(lH + |ν|)^{3/4}` is false for every
 fixed constant when `|ν|` is large against `lH` (`l = H = 1`, `1 - ν` highly composite).
* `Avg` (line 902): `|copSum ξ| ≤ |copSum σ|` for some unimodular `σ`, when `|ξ_p| ≤ 1`.
* `HnuBound` (line 889-890): `|H_ν| ≤ ψm · 4 L^{3A0}/Y`, and `H_ν(t) = 0` for `|t| > T0 |ν| Y`.
* `PairCount` (line 887): the `V`-normalized number of pairs `a, b ≤ 4Y`, and of those with a
 common prime.
* `PairBound` (lines 887, 894-898): for one pair `Y ≤ a, b ≤ 4Y` with `(ab, ν) = 1`, the absolute
 sum of the raw terms (both forms) and of the comparison terms.
* `PrimCore` (line 947): exact form of the primitivity step with explicit `Z`, `T0`.
Statements in the regime of `HBody` (`∃ C x0, ∀ x ≥ x0, ...`, hypotheses copied from `HBody`):
* `Prim` (line 947): `Dfull - Dprim` at coprime band pairs is the sum of the `t = 0` comparison
 terms at non-primitive positions.
* `Scales` (lines 1029-1035, (U2)): a number of dyadic scales `n ≤ L` with `2^n Y M ≤ x^2` above every
 omission product; band primes are below `Z = exp(L^{1-κ})`.
* `GcdBound` (line 887): `|gcdSum| ≤ C Y M N (Sa Sb)^2 L^{3A0+3} / f`.
* `T0Bound` (line 947): the coprime sum of `σ(a) conj σ(b) (Dfull - Dprim)` is `≤ C M N (Sa Sb)^2 L^{3A0+3}`.
* `WIns` (lines 1031-1035): from `WIn`, the coprime sum of `σ(a) conj σ(b) (1 - w) Dprim` is
 `≤ C Y M N (Sa Sb)^2 L^{3A0+4} / f`.
Composition: `H` from `Split`, `Avg`, `Scales`, `GcdBound`, `T0Bound`, `WIns` (and `Inputs`).
-/

namespace EngineHeadPlan

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-! ## Explicit leaves -/

/-- Tau2 (lines 894, 947): `∑_{1 ≤ n ≤ T} τ(n)^2 ≤ T (1 + log T)^3`. -/
def Tau2 : Prop :=
  ∀ T : ℕ, (∑ n ∈ Finset.Icc 1 T, ((Nat.divisors n).card : ℝ) ^ 2) ≤
    (T : ℝ) * (1 + Real.log (T : ℝ)) ^ 3

/-- Tau1 (line 887): for `l ≥ 1` coprime to `ν`, `∑_{1 ≤ h ≤ H} τ(lh - ν)^2 ≤ 4 (H + (lH + |ν|)^{3/4})
(1 + log(lH + |ν|))^3`; terms with `lh - ν ≤ 0` are `τ(0) = 0` (`Int.toNat`). -/
def Tau1 : Prop :=
  ∀ (l Hh : ℕ) (ν : ℤ), 1 ≤ l → Int.gcd (l : ℤ) ν = 1 →
    (∑ h ∈ Finset.Icc 1 Hh, ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2) ≤
      4 * ((Hh : ℝ) + ((l : ℝ) * (Hh : ℝ) + |(ν : ℝ)|) ^ (3 / 4 : ℝ)) *
        (1 + Real.log ((l : ℝ) * (Hh : ℝ) + |(ν : ℝ)|)) ^ 3

/-- Avg (line 902): for `ξ` in the closed unit disc on every natural, some `σ` unimodular on every
natural has `|copSum ξ| ≤ |copSum σ|`. (For coprime `a, b` each prime occurs at most once in
`ξ(a) conj ξ(b)`, so `copSum` is real-affine in each `ξ_p`; a point of the disc is the mean of two points
of the circle.) -/
def Avg : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
    ∃ σ : ℕ → ℂ, (∀ p : ℕ, ‖σ p‖ = 1) ∧
      ‖copSum X k L A0 ν M N ξ α β‖ ≤ ‖copSum X k L A0 ν M N σ α β‖

/-- HnuBound (lines 889-890): `|H_ν(t;a,b)| ≤ ψm |M_ν| ≤ ψm · 4 L^{3A0}/Y`, and `H_ν(t;a,b) = 0` when
`|t| > T0 |ν| Y`. -/
def HnuBound : Prop :=
  ∀ (k : Kern) (L A0 ψm T0 : ℝ) (ν t : ℤ) (a b : ℕ),
    ν ≠ 0 → 0 ≤ L → 0 < k.Y → (∀ u : ℝ, |k.ψ1 u| ≤ ψm) → (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    ‖Hnu k L A0 ν t a b‖ ≤ ψm * (4 * L ^ (3 * A0) / k.Y) ∧
    (T0 * |(ν : ℝ)| * k.Y < |(t : ℝ)| → Hnu k L A0 ν t a b = 0)

open Classical in
/-- PairCount (line 887): with the normalization `∏ V_i^{-2}`, at most `16 Y^2` pairs `a, b ≤ 4Y`, and at
most `16 Y^2 ∑_{i,j} ∑_{p ∈ P_i ∩ P_j} (p^2 V_i V_j)^{-1}` such pairs with a common prime factor. -/
def PairCount : Prop :=
  ∀ (X : Data) (Y : ℝ), 0 ≤ Y →
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) ≤ 16 * Y ^ 2 ∧
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) ≤
      16 * Y ^ 2 * ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
        (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j)

open Classical in
/-- PairBound (lines 887, 894-898): for one pair `Y ≤ a, b ≤ 4Y` with `(a, ν) = (b, ν) = 1`, the absolute
sum over the four-fold box of `1_{rawQ} + 1_{(a,b)=1, t = ν(a-b)} + |H_ν(t;a,b)|`, `t = bmk - ars`, is at most
`(Sa Sb)^2 (MN/Y) (5 + log MN)^3 (120 + 16 ψm (2 T0 |ν| + 1) L^{3A0})`. (Raw: `Tau1` with `H = ⌊5MN/Y⌋`,
using `Y^4 ≤ MN`; comparison: `HnuBound` and `Tau2` at `T = ⌊4MN⌋`.) -/
def PairBound : Prop :=
  ∀ (k : Kern) (L A0 ψm T0 : ℝ) (ν : ℤ) (M N Sa Sb : ℝ) (α β : ℤ → ℂ) (a b : ℕ),
    ν ≠ 0 → 0 ≤ L → 1 ≤ k.Y → 0 ≤ T0 →
    (∀ u : ℝ, |k.ψ1 u| ≤ ψm) → (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    0 < M → 0 < N → (|ν| : ℝ) < M * N → k.Y ^ 4 ≤ M * N →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
    (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N) → (∀ s : ℤ, ‖β s‖ ≤ Sb) →
    k.Y ≤ (a : ℝ) → (a : ℝ) ≤ 4 * k.Y → k.Y ≤ (b : ℝ) → (b : ℝ) ≤ 4 * k.Y →
    Int.gcd (a : ℤ) ν = 1 → Int.gcd (b : ℤ) ν = 1 →
    (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
          ((if rawQ ν a b m kk r s then 1 else 0) +
            (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
              then 1 else 0) +
            ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖)) ≤
      (Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
        (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * L ^ (3 * A0))

/-- PrimCore (line 947), exact: if `β` is `Z`-sifted, `ψ_1` vanishes beyond `T0`, `T0 |ν| Y < Z`,
`a ≠ b`, and `|ν(a-b)| < Z` whenever `η(a/Y) η(b/Y) ≠ 0`, then `Dfull - Dprim` is the sum, over the
non-primitive positions with `t = bmk - ars = 0`, of the comparison terms `-α_m conj α_r β_k conj β_s H_ν(0;a,b)`
(times `η(a/Y) η(b/Y)`). Coprimality of `a, b` is not needed. -/
def PrimCore : Prop :=
  ∀ (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N T0 Z : ℝ) (a b : ℕ),
    ν ≠ 0 → 0 < k.Y → a ≠ b →
    (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    (∀ s : ℤ, β s ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ s) →
    T0 * |(ν : ℝ)| * k.Y < Z →
    (k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) ≠ 0 → |(ν : ℝ) * ((a : ℝ) - (b : ℝ))| < Z) →
    Dfull k L A0 ν α β M N a b - Dprim k L A0 ν α β M N a b =
      ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = 0 then
              -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) * Hnu k L A0 ν 0 a b)
            else 0

/-! ## Statements in the regime of `HBody` -/

/-- Prim (line 947), in the regime of `HBody` (its hypotheses, without `ξ`): for every pair of band
products `a, b` with `(a,b) = 1`, `Dfull(a,b) - Dprim(a,b)` is the sum of the comparison terms with
`t = 0` at non-primitive positions. -/
def Prim : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ∀ a b : Tup X, Nat.Coprime (aval a) (aval b) →
          Dfull k (Real.log x) A0 ν α β M N (aval a) (aval b) -
              Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b) =
            ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                  if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
                      (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then
                    -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                      Hnu k (Real.log x) A0 ν 0 (aval a) (aval b))
                  else 0

/-- Scales (lines 1029-1035, (U2)): under `RootHyp` at `L = log x` and `J = ⌊L^κ⌋`, for large `x` and
`x^{1/6} ≤ N`, `MN ≤ x^2`, there is `n ≤ L` with `2^n Y M ≤ x^2` above every omission product of every
admissible list; and every band prime is at most `Z = exp(L^{1-κ})`. -/
def Scales : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm : ℝ) (ψ : ℝ → ℝ),
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < Cflat → 0 < cY → 0 < cθ →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∃ n : ℕ, (n : ℝ) ≤ Real.log x ∧ 2 ^ n * k.Y * M ≤ x ^ (2 : ℝ) ∧
          ∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) ∧
        (∀ i : Fin X.K, ∀ p ∈ P X i, (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)))

/-- GcdBound (line 887), in the regime of `HBody` (its hypotheses verbatim):
`|gcdSum| ≤ C Y M N (Sa Sb)^2 L^{3A0+3} / f`, `f = BFirst = exp(w_1)`. -/
def GcdBound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖ ≤
          C * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x ^ (3 * A0 + 3) *
            (BFirst K0 hK0 X hX)⁻¹

/-- T0Bound (line 947), in the regime of `HBody` (its hypotheses with a unimodular `σ` for `ξ`): the
coprime sum of `σ(a) conj σ(b) (Dfull - Dprim)` (by `Prim`, the `t = 0` comparison terms) is at most
`C M N (Sa Sb)^2 L^{3A0+3}`. -/
def T0Bound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ = 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
            ∑ a : Tup X, ∑ b : Tup X,
              if Nat.Coprime (aval a) (aval b) then
                sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
                  (Dfull k (Real.log x) A0 ν α β M N (aval a) (aval b) -
                    Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b))
              else 0‖ ≤
          C * (M * N) * (Sa * Sb) ^ 2 * Real.log x ^ (3 * A0 + 3)

/-- WIns (lines 1031-1035), from the closed `WIn`, in the regime of `HBody` (its hypotheses with a
unimodular `σ` for `ξ`): the coprime sum of `σ(a) conj σ(b) (1 - w(a,b)) Dprim(a,b)` is at most
`C Y M N (Sa Sb)^2 L^{3A0+4} / f`. -/
def WIns : Prop :=
  WIn →
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ = 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
            ∑ a : Tup X, ∑ b : Tup X,
              if Nat.Coprime (aval a) (aval b) then
                sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * ((1 - wAB X a b : ℝ) : ℂ) *
                  Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)
              else 0‖ ≤
          C * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x ^ (3 * A0 + 4) *
            (BFirst K0 hK0 X hX)⁻¹

end EngineHeadPlan
