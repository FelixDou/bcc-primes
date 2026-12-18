import ZsTargets

/-!
# Decomposition of ZetaSum into frozen statements (the paper lines 1085-1122)

Statements only: every declaration below is a closed `Prop`. Nothing is proved in this file.
Paper: *Two-point Chowla and multiplicative functions at shifted primes*.
Imports `ZsTargets` (targets `ArcsZS.Z`, `ArcsZS.S2`; sha256 begins `ee22e31607960124`), hence `ZsDefs`
(`FordZeta`, `ZAt`; `235ada4538ce675b`), `MvTargets` (`SparseCount`; `04f57f4dfc4761fa`) and `MvDefs`
(`dpoly`, `Ps`; `94f29a5f56392aad`).

The internal route of `Z` (the Perron step, lines 1093-1097) is deliberately not frozen here.

How the pieces of `S2` compose (each arrow is a proof that assumes exactly the named statements):
* `Dual ∧ Sep → ClassBound`. For one class `A` (integers pairwise at least `3` apart, the paper's one residue class
 mod `3`), apply `Dual` with `b = β`, `K = Icc (⌊N'⌋₊+1) ⌊2N'⌋₊` (the support of `β`) and `M` the row-sum bound:
 `G_{I,I} = card K ≤ N' + 1`; for `I ≠ J`, `ZAt` at `N = N'`, `u = t_I - t_J`, `a = ⌊N'⌋₊ + 1`, `b = 2N'` gives
 `|G_{I,J}| ≤ Cz (N'/|t_I - t_J| + N'^{1-cz})`; `Sep` bounds `∑_{J ≠ I} 1/|t_I - t_J|`. `ZAt` forces `Cz ≥ 0`
 (its instance with `a > b`, an empty sum).
* `ClassBound ∧ S2Arith → S2` (with `SparseCount`, the hypothesis of `S2`). Split `S` into the three classes
 `n % 3 = r`; each lies in `|n| ≤ R := cX x L^B + 1`; `SparseCount` gives `|S| ≤ exp((2As+2)L/Cflat)`;
 `∑_k |β_k|² ≤ (N'+1) L^{2Cb}`; `S2Arith` does the arithmetic of line 1121.
* `Plan` is the conjunction of all statements of this file.
-/

namespace ArcsZSPlan

open ArcsMV ArcsZS

/-- **Small** (line 1093, "comparison with the integral gives `∑_{n∈J} n^{iu} = ∫_J y^{iu} dy + O(1+u)`"; the stage
calls it line 1090). For `0 < N ≤ a ≤ b ≤ 2N` and every real `u`,
`|∑_{a ≤ n ≤ b} n^{iu} - ∫_a^b y^{iu} dy| ≤ 3 (1 + |u|)`, the integral being the interval integral.
Stronger than the paper uses: no range condition on `u` (the paper applies it for `1 ≤ u ≤ N^{1/3}`).
`a ≤ b` is needed: for `a > b` the sum is empty but `∫_a^b` is signed and can be of size `N/|u|`. -/
def Small : Prop :=
  ∀ (N u a b : ℝ), 0 < N → N ≤ a → a ≤ b → b ≤ 2 * N →
    ‖(∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)) -
        ∫ y in a..b, (y : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ 3 * (1 + |u|)

/-- **ZetaRight** (line 1097, "the elementary bound `ζ(σ+iτ) ≪ log(|τ|+2)` for `σ ≥ 1`, `|τ| ≥ 1`"), with the explicit
constant `5`: `|ζ(σ + iτ)| ≤ 5 log(|τ| + 2)` for real `σ ≥ 1` and `|τ| ≥ 1` (Mathlib's `riemannZeta`; `σ = 1` included;
`s = 1` is excluded by `|τ| ≥ 1`). -/
def ZetaRight : Prop :=
  ∀ σ τ : ℝ, 1 ≤ σ → 1 ≤ |τ| →
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ 5 * Real.log (|τ| + 2)

/-- **Dual** (line 1119, the duality inequality), exact. For a finite set `I` of integer indices with real points `t_i`,
a finite set `K` of naturals `k ≥ 1`, complex `b_k`, and any `M ≥ 0` bounding every row sum
`∑_{j ∈ I} |G_{i,j}|`, `G_{i,j} = ∑_{k ∈ K} k^{i (t_i - t_j)}`:
`∑_{i ∈ I} |∑_{k ∈ K} b_k k^{i t_i}|² ≤ M ∑_{k ∈ K} |b_k|²`.
With `M` the maximum row sum (for `I` non-empty) this is the paper's display; `0 ≤ M` covers `I = ∅`.
`k ≥ 1` is needed so that `k^{i(t_i - t_j)} = k^{i t_i} · conj(k^{i t_j})` (false at `k = 0` in Mathlib). -/
def Dual : Prop :=
  ∀ (I : Finset ℤ) (t : ℤ → ℝ) (K : Finset ℕ) (b : ℕ → ℂ) (M : ℝ),
    (∀ k ∈ K, 1 ≤ k) → 0 ≤ M →
    (∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤ M) →
    ∑ i ∈ I, ‖∑ k ∈ K, b k * (k : ℂ) ^ ((t i : ℂ) * Complex.I)‖ ^ 2 ≤ M * ∑ k ∈ K, ‖b k‖ ^ 2

/-- **Pins** (stage step 2). (1) The literals: `76.2 = 381/5`, `4.45 = 89/20` in `ℝ`. (2) `FordZeta` with the
rational literals, as an equivalence. (3) Its right side at `σ = 1` is `76.2 (log t)^{2/3}` (here `0^{3/2} = 0`).
(4) At `σ = 1/2` it is `76.2 t^{4.45 (1/2)^{3/2}} (log t)^{2/3}`, and `(1/2)^{3/2} = √2/4`. (5) `ζ(2) = π²/6`, which
fixes `riemannZeta` as the analytic zeta function. (6) The sum of `ZAt` at `a = b = m`, an integer `≥ 1`, is the single
term `m^{iu}`, of norm `1`. (7) For `0 ≤ b < a` the sum of `ZAt` is empty. (8) The sign of the exponent:
`2^{iu} = i` at `u = π/(2 log 2)` (`n^{-iu}` would give `-i`). -/
def Pins : Prop :=
  (76.2 : ℝ) = 381 / 5 ∧ (4.45 : ℝ) = 89 / 20 ∧
  (FordZeta ↔ ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        381 / 5 * t ^ (89 / 20 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)) ∧
  (∀ t : ℝ, 76.2 * t ^ (4.45 * (1 - (1 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) =
      76.2 * Real.log t ^ (2 / 3 : ℝ)) ∧
  (∀ t : ℝ, 76.2 * t ^ (4.45 * (1 - (1 / 2 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) =
      76.2 * t ^ (4.45 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)) ∧
  (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 2 / 4 ∧
  riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 ∧
  (∀ (m : ℕ) (u : ℝ), 1 ≤ m →
      ∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) =
        (m : ℂ) ^ ((u : ℂ) * Complex.I) ∧
      ‖∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1) ∧
  (∀ a b u : ℝ, 0 ≤ b → b < a →
      ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) = 0) ∧
  (2 : ℂ) ^ (((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I) = Complex.I

/-- **FordOne** (stage "Non-vacuity": `FordZeta` at `σ = 1` is consistent with a proved elementary bound).
`ZetaRight` implies `FordZeta`'s inequality at `σ = 1`, written exactly as `FordZeta`'s body at `σ = 1`, for
`3 ≤ t ≤ e^{1000}` (there `5 log(t+2) ≤ 76.2 (log t)^{2/3}`; beyond about `e^{3550}` Ford's bound is the stronger one).
This is no check of `FordZeta` itself; none exists in Lean. -/
def FordOne : Prop :=
  ZetaRight → ∀ t : ℝ, 3 ≤ t → t ≤ Real.exp 1000 →
    ‖riemannZeta (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      76.2 * t ^ (4.45 * (1 - (1 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)

/-- **NonVacS2** (stage "Non-vacuity" of `S2`, lines 1100-1107, 1117-1121). There are fixed `cz ∈ (0, 1)` and
`As, B, ϑ, Cb, Cflat, cX` satisfying every fixed-parameter hypothesis of `S2Body`, with `Cflat ≥ 6(2As+2)/cz`, such
that for arbitrarily large `x` there are `X, P, u, N', Pset, v, β, S, τ` satisfying every other hypothesis of
`S2Body` except `ZAt`, written out exactly as in its frozen body, with `x ≤ X` (the paper's `X ≍ x`), `S` non-empty,
`β` not identically zero, and the left side of `S2Body`'s conclusion positive.
Intended witnesses: `cz = 1/2`, `As = 1`, `B = 1`, `ϑ = 1/2`, `Cb = 0`, `cX = 1`, `Cflat = 48 = 6(2·1+2)/(1/2)`; `X = x`,
`u = 0`, `v ≡ 1`, `S = {0}` with witness `t = 0`, `τ = 0`, `P ≈ (log x)^{48}` a block carrying many primes
(Chebyshev, as in MeanValue `NonVacB`), `Pset` its primes, `N' = x^{1/6}`, `β` the indicator of `⌊N'⌋₊ + 1`. -/
def NonVacS2 : Prop :=
  ∃ (cz As B ϑ Cb Cflat cX : ℝ), 0 < cz ∧ cz < 1 ∧ 0 < As ∧ 0 < B ∧ 0 < ϑ ∧ ϑ < 1 ∧ 0 ≤ Cb ∧ 0 < cX ∧
    1 ≤ Cflat ∧ 6 * (2 * As + 2) / cz ≤ Cflat ∧
    ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (X P u N' : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (β : ℕ → ℂ) (S : Finset ℤ) (τ : ℤ → ℝ),
        x ≤ X ∧
        0 < X ∧ X ≤ cX * x ∧
        Real.log x ^ Cflat ≤ 2 * P ∧ Real.log P ≤ Real.log x ^ ϑ ∧
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) ∧
        (∀ p : ℕ, ‖v p‖ ≤ 1) ∧
        x ^ (1 / 6 : ℝ) ≤ N' ∧
        (∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') ∧
        (∀ k : ℕ, ‖β k‖ ≤ Real.log x ^ Cb) ∧
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) ∧
        (∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n ≤ (n : ℝ) + 1) ∧
        S.Nonempty ∧ (∃ k : ℕ, β k ≠ 0) ∧
        0 < ∑ n ∈ S, ‖((N' : ℂ))⁻¹ * dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2

/-- **Sep** (line 1121, "the points are separated, so that `∑_{J≠I} |t_I - t_J|^{-1} ≪ log(2 + |𝓘|) ≪ L`"), in the
form the proof uses. For a finite set `A` of integers pairwise at least `3` apart (one residue class mod `3`), all
with `|m| ≤ R`, points `t_m ∈ [m, m+1]`, and `n ∈ A`: `∑_{m ∈ A, m ≠ n} 1/|t_n - t_m| ≤ 3 (1 + log(2R + 1))`.
(Proof: `|t_n - t_m| ≥ |n - m| - 1 ≥ (2/3)|n - m|` and `0 < |n - m| ≤ 2R`, then the harmonic sum.) The paper's bound
by `log(2 + |𝓘|)` is not needed: only `≪ L` is used, and `R ≍ x L^B`. -/
def Sep : Prop :=
  ∀ (A : Finset ℤ) (t : ℤ → ℝ) (R : ℝ) (n : ℤ), n ∈ A →
    (∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1) →
    (∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|) →
    (∀ m ∈ A, |(m : ℝ)| ≤ R) →
    ∑ m ∈ A.erase n, 1 / |t n - t m| ≤ 3 * (1 + Real.log (2 * R + 1))

/-- **ClassBound** (lines 1117-1121, one residue class, exact). For constants with `ZAt (1/6) 2 cz Cz x1`, every
`x ≥ max x1 1`, `N' ≥ x^{1/6}`, `R ≥ 0` with `2R + 2 ≤ x^2`, `β` supported on `N' < k ≤ 2N'`, a finite set `A` of
integers pairwise at least `3` apart with `|m| ≤ R`, and points `t_m ∈ [m, m+1]`:
`∑_{m ∈ A} |dpoly ⌊2N'⌋₊ β (t_m)|² ≤ ((N'+1) + Cz N' · 3(1 + log(2R+1)) + Cz |A| N'^{1-cz}) ∑_{k ≤ 2N'} |β_k|²`.
The bracket bounds the row sums: `G_{I,I} ≤ N' + 1`, `ZAt` for `I ≠ J` (there `2 ≤ |t_I - t_J| ≤ 2R + 2 ≤ x^2`),
then `Sep`. `0 ≤ R` is needed: for `A = ∅` and `2R + 1 ∈ (-1, 0)` the logarithm is very negative. -/
def ClassBound : Prop :=
  ∀ (cz Cz x1 : ℝ), ZAt (1 / 6) 2 cz Cz x1 →
  ∀ (x N' R : ℝ) (β : ℕ → ℂ) (A : Finset ℤ) (t : ℤ → ℝ),
    x1 ≤ x → 1 ≤ x → x ^ (1 / 6 : ℝ) ≤ N' → 0 ≤ R → 2 * R + 2 ≤ x ^ (2 : ℝ) →
    (∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') →
    (∀ m ∈ A, |(m : ℝ)| ≤ R) →
    (∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|) →
    (∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1) →
    ∑ m ∈ A, ‖dpoly ⌊2 * N'⌋₊ β (t m)‖ ^ 2 ≤
      ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2

/-- **S2Arith** (line 1121, "`|𝓘| N'^{-c_z} ≤ 1`, since `N' ≥ x^{1/6}` and `(2A_s+2)/C_♭ ≤ c_z/6`. So the maximum is
`≪ N'L`, and the sum is `≪ L^{2C+1}`"), the arithmetic in exact form. For the fixed constants of `S2Body` with `Cz ≥ 0`
there are `K, x0` such that for `x ≥ x0`, `L = log x`: `1 ≤ x`; `2R + 2 ≤ x^2` for `R = cX x L^B + 1`; and for every
`N' ≥ x^{1/6}` and `0 ≤ s ≤ exp((2As+2)L/Cflat)` (`s` is `|S|`):
`3 ((N'+1) + Cz N' · 3(1 + log(2R+1)) + Cz s N'^{1-cz}) (N'+1) L^{2Cb} / N'² ≤ K L^{2Cb+1}`.
(`K = 12 + 60 Cz` works for large `x`.) -/
def S2Arith : Prop :=
  ∀ (cz Cz As B Cb Cflat cX : ℝ), 0 < cz → 0 ≤ Cz → 0 < As → 0 < B → 0 ≤ Cb → 0 < cX → 1 ≤ Cflat →
    6 * (2 * As + 2) / cz ≤ Cflat →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      1 ≤ x ∧ 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ (2 : ℝ) ∧
      ∀ N' s : ℝ, x ^ (1 / 6 : ℝ) ≤ N' → 0 ≤ s → s ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat) →
        3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
              Cz * s * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) / N' ^ 2 ≤
          K * Real.log x ^ (2 * Cb + 1)

/-- **Plan**: the conjunction of all statements of this file (the decomposition of ZetaSum). Close it last. -/
def Plan : Prop :=
  Small ∧ ZetaRight ∧ Dual ∧ Pins ∧ FordOne ∧ NonVacS2 ∧ Sep ∧ ClassBound ∧ S2Arith

end ArcsZSPlan
