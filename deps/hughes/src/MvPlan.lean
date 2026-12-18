import MvDefs
import MvTargets

/-!
# Decomposition of MeanValue into frozen statements (the paper lines 1062-1065, 1100-1115)

Statements only: every declaration below is a closed `Prop`. Nothing is proved in this file.
Paper: *Two-point Chowla and multiplicative functions at shifted primes*.
Definitions `ArcsMV.dpoly`, `ArcsMV.Ps` come from `MvDefs` (sha256 begins `94f29a5f56392aad`); the targets
`ArcsMV.MV`, `ArcsMV.MVpts`, `ArcsMV.SparseCount` come from the shapes module (sha256 begins `04f57f4dfc4761fa`).

How the pieces compose (each arrow is a proof that assumes exactly the named statements):
* `OffDiag → MV`. Expand `|dpoly N a t|²`. The diagonal gives `T ∑ |a_n|²`. An off-diagonal term is at most
 `2 |a_n a_m| / |log n - log m|`, and `2 |a_n a_m| ≤ |a_n|² + |a_m|²` with `OffDiag` gives `4 N (1 + log N) ∑ |a_n|²`.
* `MV ∧ Sob → MVpts`. Apply `Sob` at each point. The intervals `[t_r - 1/2, t_r + 1/2]` do not overlap and lie in
 `[T0 - 1/2, T0 + T + 1/2]`, of length `T + 1`. Use `2 |F| |F'| ≤ λ |F|² + λ⁻¹ |F'|²` with `λ = log N`, and `MV` for
 `F` and for `F' = dpoly N (fun n => a n * (i log n))`, whose coefficients have `|a_n i log n| ≤ |a_n| log N`.
* `MVpts ∧ Coef → SparseMV`. `Ps P Pset v (t + u) ^ j = P^{-j} (∑_p (v_p p^{iu}) p^{it})^j` is a `dpoly N c` by `Coef`.
 Split `S` by parity; the chosen points of one class are more than `1` apart and lie in `[-Y, Y]`.
* `SparseMV ∧ SparseArith → SparseCount`. Put `Y = X L^B`, `T0 = 4 Y`, `η = L^{-As}`. If `T0 < 2P`, then `S` has at
 most `2 Y + 2` elements. Otherwise take `j ≥ 1` with `(2P)^j ≤ T0 < (2P)^{j+1}`, `N = ⌊(2P)^j⌋₊`, and use
 `|Pset| < 2P`.
* `Plan` is the conjunction of all statements of this file.
-/

namespace ArcsMVPlan

open ArcsMV

/-- **Coef** (stage line 1109; the expansion `F(t) = P_s(t+u)^j = ∑_{n ≤ (2P)^j} c_n n^{it}` and the bound
"by unique factorization, `∑_n |c_n|² ≤ P^{-2j} j! |𝒫|^j`" are in the paragraph at line 1111).
For a finite set `Pset` of primes, `|v_p| ≤ 1` on `Pset`, every `j`, and every natural `N` with `N ≥ 1` and
`N ≥ p^j` for all `p ∈ Pset` (so any `N ≥ max(1, (max Pset)^j)`), there is `c` with
`(∑_{p ∈ Pset} v_p p^{it})^j = dpoly N c t` for every real `t`, and `∑_{1 ≤ n ≤ N} |c_n|² ≤ j! |Pset|^j`.
How `c` is given: existentially. On `[1, N]` it is unique, since the functions `n^{it}` are linearly independent,
and it equals `c_n = ∑_{(p_1, …, p_j) ∈ Pset^j, p_1 ⋯ p_j = n} v_{p_1} ⋯ v_{p_j}`.
How `SparseCount` uses it: apply it to `w_p = v_p p^{iu}` (still `|w_p| ≤ 1`) and multiply `c` by `P^{-j}`. That gives
`Ps P Pset v (t + u) ^ j = dpoly N c' t` with `∑ |c'_n|² ≤ P^{-2j} j! |Pset|^j`, for instance with `N = ⌊(2P)^j⌋₊`
when `Pset ⊂ [P, 2P)`. -/
def Coef : Prop :=
  ∀ (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ),
    (∀ p ∈ Pset, p.Prime) → (∀ p ∈ Pset, ‖v p‖ ≤ 1) →
    1 ≤ N → (∀ p ∈ Pset, p ^ j ≤ N) →
    ∃ c : ℕ → ℂ,
      (∀ t : ℝ, (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ j = dpoly N c t) ∧
      ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤ (j.factorial : ℝ) * (Pset.card : ℝ) ^ j

/-- **Sob** (line 1111: "`|F(t)|² ≪ ∫_{t-1/2}^{t+1/2} (|F|² + |FF'|)`"), with explicit constants `1` and `2`.
For `F = dpoly N a` and every real `t`,
`|F(t)|² ≤ ∫_{t-1/2}^{t+1/2} (|F(s)|² + 2 |F(s)| |F'(s)|) ds`.
How `F'` is expressed: as the Dirichlet polynomial `dpoly N (fun n => a n * (i log n))`, the termwise derivative of
`F`. This is the form `MVpts` uses, because `MV` then applies to `F'` directly. -/
def Sob : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (t : ℝ),
    ‖dpoly N a t‖ ^ 2 ≤
      ∫ s in (t - 1 / 2)..(t + 1 / 2),
        (‖dpoly N a s‖ ^ 2 +
          2 * ‖dpoly N a s‖ * ‖dpoly N (fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))) s‖)

/-- **PinDpoly** (pins of `dpoly`, lines 1062 and 1111; stage step 2).
`dpoly 0 a t = 0`; `dpoly 1 a t = a_1` (so the range is `1 ≤ n ≤ N`: `n = 0` is excluded, which matters because
`0 ^ 0 = 1` in Mathlib); and for `a_n = n`: `dpoly 2 a 0 = 1 + 2 = 3`, `dpoly 2 a (2π / log 2) = 3` (there
`2^{it} = e^{2πi} = 1`), and `dpoly 2 a (π / (2 log 2)) = 1 + 2i` (there `2^{it} = e^{iπ/2} = i`, which fixes the sign of
the exponent: `n^{-it}` would give `1 - 2i`). -/
def PinDpoly : Prop :=
  (∀ (a : ℕ → ℂ) (t : ℝ), dpoly 0 a t = 0) ∧
  (∀ (a : ℕ → ℂ) (t : ℝ), dpoly 1 a t = a 1) ∧
  dpoly 2 (fun n => (n : ℂ)) 0 = 3 ∧
  dpoly 2 (fun n => (n : ℂ)) (2 * Real.pi / Real.log 2) = 3 ∧
  dpoly 2 (fun n => (n : ℂ)) (Real.pi / (2 * Real.log 2)) = 1 + 2 * Complex.I

/-- **PinCpow** (stage step 2): `|n^{it}| = 1` for every natural `n ≥ 1` and every real `t`. -/
def PinCpow : Prop :=
  ∀ (n : ℕ) (t : ℝ), 1 ≤ n → ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1

/-- **PinPs** (pins of `Ps` on the two-prime set `{2, 3}`, line 1100; stage step 2).
`Ps 4 {2,3} (v_p = p) 0 = (2 + 3)/4 = 5/4` (the factor is `P⁻¹`, not `P`); `Ps 2 {2,3} (v = 1_{p=2}) (π / log 2) = -1/2`
(there `2^{it} = e^{iπ} = -1`); and the general value `Ps P {2,3} v t = P⁻¹ (v_2 2^{it} + v_3 3^{it})`. -/
def PinPs : Prop :=
  Ps 4 {2, 3} (fun p => (p : ℂ)) 0 = 5 / 4 ∧
  Ps 2 {2, 3} (fun p => if p = 2 then 1 else 0) (Real.pi / Real.log 2) = -1 / 2 ∧
  ∀ (P t : ℝ) (v : ℕ → ℂ), Ps P {2, 3} v t =
    (P : ℂ)⁻¹ * (v 2 * (2 : ℂ) ^ ((t : ℂ) * Complex.I) + v 3 * (3 : ℂ) ^ ((t : ℂ) * Complex.I))

/-- **PinInt** (the integral in `MV`, line 1062; stage step 2). For `T ≥ 0` the interval integral
`∫_{T0}^{T0+T} |dpoly N a t|² dt` of `MV` is the Lebesgue integral over `[T0, T0 + T]`, and the integrand is
integrable there (so the integral is not Lean's junk value `0` of a non-integrable function). -/
def PinInt : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 T : ℝ), 0 ≤ T →
    (∫ t in T0..(T0 + T), ‖dpoly N a t‖ ^ 2) = (∫ t in Set.Icc T0 (T0 + T), ‖dpoly N a t‖ ^ 2) ∧
    MeasureTheory.IntegrableOn (fun t => ‖dpoly N a t‖ ^ 2) (Set.Icc T0 (T0 + T))

/-- **NonVacA** (non-vacuity (a) of `MV`, line 1062). `MV` is sharp in its main term.
(1) `N = 1`: `∫_{T0}^{T0+T} |dpoly 1 a t|² dt = T |a_1|²` for every `a`, `T0`, `T` (against the bound `(T + 4) |a_1|²`).
(2) `N = 2`, `a = (1, 1)`, `T0 = 0`: `∫_0^T |1 + 2^{it}|² dt = 2T + 2 sin(T log 2)/log 2 ≥ T = T ∑ |a_n|² / 2`
for every `T ≥ 0`; this one exercises the oscillating term `2^{it}`. -/
def NonVacA : Prop :=
  (∀ (a : ℕ → ℂ) (T0 T : ℝ),
    (∫ t in T0..(T0 + T), ‖dpoly 1 a t‖ ^ 2) = T * ∑ n ∈ Finset.Icc 1 1, ‖a n‖ ^ 2) ∧
  (∀ T : ℝ, 0 ≤ T →
    T * (∑ _n ∈ Finset.Icc 1 2, ‖(1 : ℂ)‖ ^ 2) / 2 ≤
      ∫ t in (0 : ℝ)..T, ‖dpoly 2 (fun _ => (1 : ℂ)) t‖ ^ 2)

/-- **NonVacB** (non-vacuity (b) of `SparseCount`, lines 1100-1107, in the regime the paper uses). There are fixed
constants `As, B, ϑ, Cflat, cX` admissible for `SparseCount`, with `(2 As + 2)/Cflat < 1` (so the bound
`exp((2As+2)L/Cflat) = x^{(2As+2)/Cflat}` is below the trivial count `≈ 2 X L^B` when `X ≍ x`) and `As ≤ Cflat`, such that
for arbitrarily large `x` there are `X ∈ [x, cX x]`, `P`, `u`, `Pset`, `v` and a non-empty `S` satisfying every
hypothesis of `SparseCount`, written out exactly as in its frozen body. The extra condition `x ≤ X` is the paper's
`X ≍ x`. (By `|Ps(t)| ≤ |Pset|/P`, this needs more than `P L^{-As}` primes in `[P, 2P)`: Bertrand's single prime does not
suffice.) -/
def NonVacB : Prop :=
  ∃ (As B ϑ Cflat cX : ℝ), 0 < As ∧ 0 < B ∧ 0 < ϑ ∧ ϑ < 1 ∧ 1 ≤ Cflat ∧ 0 < cX ∧
    (2 * As + 2) / Cflat < 1 ∧ As ≤ Cflat ∧
    ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (X P u : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (S : Finset ℤ),
        x ≤ X ∧
        0 < X ∧ X ≤ cX * x ∧
        Real.log x ^ Cflat ≤ 2 * P ∧ Real.log P ≤ Real.log x ^ ϑ ∧
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) ∧
        (∀ p : ℕ, ‖v p‖ ≤ 1) ∧
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) ∧
        S.Nonempty

/-- **OffDiag** (the off-diagonal sum in the proof of `MV`, lines 1062 and 1111). For `1 ≤ n ≤ N`,
`∑_{1 ≤ m ≤ N, m ≠ n} 1 / |log n - log m| ≤ 2 N (1 + log N)`. (Here `log n - log m = log(n/m)`; the proof is
`|log(n/m)| ≥ |n - m|/N` and `∑_{m ≠ n} 1/|n - m| ≤ 2 (1 + log N)`.) -/
def OffDiag : Prop :=
  ∀ (N n : ℕ), n ∈ Finset.Icc 1 N →
    ∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤
      2 * (N : ℝ) * (1 + Real.log (N : ℝ))

/-- **SparseMV** (lines 1111-1115: the display `∑_I |F(t_I)|² ≪ T_0 L ∑_n |c_n|²` and
`|𝓘| ≪ L^{2A_s j} T_0 L j! (2/P)^j`), in exact form and with no asymptotics. Let `P > 0`, `Y ≥ 0`, `η > 0`, `Pset` a
finite set of primes with `|v_p| ≤ 1` on it, and `N ≥ 1` with `p^j ≤ N` for all `p ∈ Pset`. If every `n ∈ S ⊂ ℤ` has a
`t ∈ [n, n+1)` with `|t| ≤ Y` and `|Ps P Pset v (t + u)| > η`, then
`|S| η^{2j} ≤ 2 (2Y + 1 + 4N(1 + log N)) (1 + 2 log N) j! |Pset|^j / P^{2j}`.
(Proof from `MVpts` and `Coef`: `F = Ps(· + u)^j`, two classes of `S` by parity, `MVpts` on `[-Y, Y]` for each.) -/
def SparseMV : Prop :=
  ∀ (P u Y η : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ) (S : Finset ℤ),
    0 < P → 0 ≤ Y → 0 < η →
    (∀ p ∈ Pset, p.Prime) → (∀ p ∈ Pset, ‖v p‖ ≤ 1) →
    1 ≤ N → (∀ p ∈ Pset, p ^ j ≤ N) →
    (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y ∧ η < ‖Ps P Pset v (t + u)‖) →
    (S.card : ℝ) * η ^ (2 * j) ≤
      2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ))) *
        ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j))

/-- **SparseArith** (line 1115: "the logarithm of the right side is at most `(2A_s+1) j log L + O(j + L^ϑ)`, which is at
most `(2A_s+2)L/C_♭` for large `x`"; the module's step 3), the exponent arithmetic in exact inequalities, with the
log-form `MVpts` factor, the three residue classes of the paper (factor `3`), and `|Pset| < 2P`. For the constants of
`SparseCount` there is `x0` such that for `x ≥ x0`, `L = log x`, every `X ∈ (0, cX x]` and every `P` with
`2P ≥ L^Cflat` and `log P ≤ L^ϑ`:
(small case, `T0 = 4 X L^B < 2P`) `2 X L^B + 2 ≤ exp((2As+2)L/Cflat)`;
(main case) for every `j ≥ 1` with `(2P)^j ≤ T0 < (2P)^{j+1}` and every natural `N ∈ [1, T0]`,
`3 (2 X L^B + 1 + 4N(1 + log N)) (1 + 2 log N) j! (2P)^j / P^{2j} ≤ exp((2As+2)L/Cflat) (L^{-As})^{2j}`. -/
def SparseArith : Prop :=
  ∀ (As B ϑ Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 1 ≤ Cflat → 0 < cX →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (X P : ℝ),
      0 < X → X ≤ cX * x → Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
      (4 * (X * Real.log x ^ B) < 2 * P →
        2 * (X * Real.log x ^ B) + 2 ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat)) ∧
      (∀ j N : ℕ, 1 ≤ j →
        (2 * P) ^ j ≤ 4 * (X * Real.log x ^ B) → 4 * (X * Real.log x ^ B) < (2 * P) ^ (j + 1) →
        1 ≤ N → (N : ℝ) ≤ 4 * (X * Real.log x ^ B) →
        3 * ((2 * (X * Real.log x ^ B) + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
              (1 + 2 * Real.log (N : ℝ))) *
            ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) ≤
          Real.exp ((2 * As + 2) * Real.log x / Cflat) * (Real.log x ^ (-As)) ^ (2 * j))

/-- **Plan**: the conjunction of all statements of this file (the decomposition of MeanValue). -/
def Plan : Prop :=
  Coef ∧ Sob ∧ PinDpoly ∧ PinCpow ∧ PinPs ∧ PinInt ∧ NonVacA ∧ NonVacB ∧ OffDiag ∧ SparseMV ∧ SparseArith

end ArcsMVPlan
