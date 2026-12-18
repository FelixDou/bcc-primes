import RegDefs

/-!
# B3 of Box: the exponential-sum bound and the bound on `‖V‖²` (the paper 765-769)

Frozen definitions and closed statements; no proofs. Imports the byte-identical RegDefs.lean
(sha256 cb2fcd4e..., Core / Dirty; node n4 here) for `Reg.IsBound` and `Reg.normSq`,
and otherwise Mathlib only.

* `dZ x = |x - round x|`, the paper's `‖x‖` (distance to the nearest integer). Same body as
 `Dirty.dZ` in Dirty's frozen DirtyDefs.lean (sha256 760cc6d8...), restated here under the
 name `BoxB3.dZ` so that this file does not import the DirtyDefs chain.
* `symBox A = {h ∈ ℤ | |h| ≤ A}` as a `Finset ℤ` (pinned: `h ∈ symBox A ↔ |h| ≤ A` for every real `A`).
* `mterm B x` is `min(B, ‖x‖⁻¹)` when `‖x‖ ≠ 0` and `B` when `‖x‖ = 0`: the paper's summand
 `min(B', ‖hξ‖⁻¹)` of line 767 at `x = hξ`. Lean's `0⁻¹ = 0` is not used: the term is `B` at `h = 0`
 and at every `h` with `hξ ∈ ℤ` (pinned).
* `e x = exp(2πix)`; `Vmat ξ A B = (e(ξhk))` with rows `h ∈ symBox A` and columns `k ∈ symBox B`,
 the paper's `V = (e(ξhk))_{|h| ≤ A', |k| ≤ B'}` (line 765).
* `Reg.IsBound M c` (RegDefs) says `0 ≤ c` and `Reg.normSq (M x) ≤ c² Reg.normSq x` for every `x`:
 `c` bounds the ℓ²→ℓ² operator norm. For `M ≥ 0`, `Reg.IsBound V (√M)` is `‖V‖² ≤ M`.

Statements (paper line 767, with the hypotheses of line 765; `A, B` are the paper's `A', B'`):
* `SumBound` : `∑_{|h| ≤ 2A} min(B, ‖hξ‖⁻¹) ≤ 16 (A/d + 1)(B + d log 2d)` (second `≪` of line 767);
* `GramBound` : `‖V‖² ≤ ∑_{|h| ≤ 2A} (2 min(B, ‖hξ‖⁻¹) + 1)` for every real `ξ` (first `≪`);
* `NormBound` : `‖V‖² ≤ 40 (A/d + 1)(B + d log 2d)`, the form line 769 uses;
* `Main = DefsPins ∧ SumBound ∧ GramBound ∧ NormBound` (the B3 root);
* `NonVac = NonVacAt 1 100 100 (1/100) 10⁴ 10⁶`: every hypothesis holds, the sum is positive, `16(…)` is
 below the term count `#{|h| ≤ 2A}·B`, and `40(…)` is below the trivial (Frobenius) bound
 `#{|h| ≤ A}·#{|k| ≤ B}` for `‖V‖²`.
-/

namespace BoxB3

/-- `‖x‖`, the distance from `x` to the nearest integer (same body as `Dirty.dZ`). -/
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

/-- The integers `h` with `|h| ≤ A`, as a finset; empty when `A < 0`. -/
noncomputable def symBox (A : ℝ) : Finset ℤ := Finset.Icc (-⌊A⌋) ⌊A⌋

/-- The summand of line 767: `min(B, ‖x‖⁻¹)` if `‖x‖ ≠ 0`, and `B` if `‖x‖ = 0`. -/
noncomputable def mterm (B x : ℝ) : ℝ := if dZ x = 0 then B else min B (dZ x)⁻¹

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- The paper's `V = (e(ξhk))_{|h| ≤ A, |k| ≤ B}` (line 765). -/
noncomputable def Vmat (ξ A B : ℝ) : Matrix (symBox A) (symBox B) ℂ :=
  fun h k => e (ξ * ((h : ℤ) : ℝ) * ((k : ℤ) : ℝ))

/-- Pins: `‖·‖` on four values; the box of integers (membership for every real `A`, three sizes);
the summand is `B` at `h = 0` and wherever `‖hξ‖ = 0`, and `min(B, ‖x‖⁻¹)` on three values; `e` on
three values and one entry of `V`; `Reg.IsBound` gives the identity of `ℂ²` the bound `1` and not
`99/100`. -/
def DefsPins : Prop :=
  dZ (3 / 10) = 3 / 10 ∧ dZ (7 / 10) = 3 / 10 ∧ dZ (-5 / 4) = 1 / 4 ∧ dZ 2 = 0 ∧
  (∀ (A : ℝ) (h : ℤ), h ∈ symBox A ↔ |(h : ℝ)| ≤ A) ∧
  (symBox (5 / 2)).card = 5 ∧ (symBox 0).card = 1 ∧ (symBox (-1 / 2)).card = 0 ∧
  (∀ B ξ : ℝ, mterm B (((0 : ℤ) : ℝ) * ξ) = B) ∧
  (∀ (B ξ : ℝ) (h : ℤ), dZ ((h : ℝ) * ξ) = 0 → mterm B ((h : ℝ) * ξ) = B) ∧
  mterm 10 (1 / 4) = 4 ∧ mterm 3 (1 / 4) = 3 ∧ mterm 10 (7 / 2) = 2 ∧
  e (1 / 4) = Complex.I ∧ e (1 / 2) = -1 ∧ e 3 = 1 ∧
  (∀ (h k : symBox 1), (h : ℤ) = 1 → (k : ℤ) = -1 → Vmat (1 / 4) 1 1 h k = -Complex.I) ∧
  Fintype.card (symBox 2) = 5 ∧
  Reg.IsBound (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 ∧
  ¬ Reg.IsBound (1 : Matrix (Fin 2) (Fin 2) ℂ) (99 / 100)

/-- (i), line 767, second inequality, with the hypotheses of line 765 (`q` is the paper's
`⌈Y/L^{A_0}⌉`): for coprime `c`, `d ≥ 1`, real `q ≥ d`, `|ξ - c/d| ≤ 1/(dq)` and reals `A, B ≥ 0`,
`∑_{|h| ≤ 2A} min(B, ‖hξ‖⁻¹) ≤ 16 (A/d + 1)(B + d log 2d)`. -/
def SumBound : Prop :=
  ∀ (c : ℤ) (d : ℕ) (q ξ A B : ℝ), 1 ≤ d → Int.gcd c d = 1 → (d : ℝ) ≤ q →
    |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * q) → 0 ≤ A → 0 ≤ B →
    ∑ h ∈ symBox (2 * A), mterm B ((h : ℝ) * ξ) ≤
      16 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ))))

/-- Line 767, first inequality, for every real `ξ` and reals `A, B ≥ 0`:
`‖V‖² ≤ ∑_{|h| ≤ 2A} (2 min(B, ‖hξ‖⁻¹) + 1)`. -/
def GramBound : Prop :=
  ∀ (ξ A B : ℝ), 0 ≤ A → 0 ≤ B →
    Reg.IsBound (Vmat ξ A B)
      (Real.sqrt (∑ h ∈ symBox (2 * A), (2 * mterm B ((h : ℝ) * ξ) + 1)))

/-- (ii), line 767 composed, the form line 769 uses: under the hypotheses of `SumBound`,
`‖V‖² ≤ 40 (A/d + 1)(B + d log 2d)`. -/
def NormBound : Prop :=
  ∀ (c : ℤ) (d : ℕ) (q ξ A B : ℝ), 1 ≤ d → Int.gcd c d = 1 → (d : ℝ) ≤ q →
    |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * q) → 0 ≤ A → 0 ≤ B →
    Reg.IsBound (Vmat ξ A B)
      (Real.sqrt (40 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ))))))

/-- The B3 root. -/
def Main : Prop := DefsPins ∧ SumBound ∧ GramBound ∧ NormBound

/-- The non-vacuity conditions at `(c, d, q, ξ, A, B)`: every hypothesis of `SumBound` and `NormBound`
holds, the sum is positive, `16 (A/d + 1)(B + d log 2d)` is strictly below the term count
`#{h : |h| ≤ 2A} · B`, and `40 (A/d + 1)(B + d log 2d)` is strictly below the Frobenius bound
`#{h : |h| ≤ A} · #{k : |k| ≤ B}` for `‖V‖²`. -/
def NonVacAt (c : ℤ) (d : ℕ) (q ξ A B : ℝ) : Prop :=
  (1 ≤ d ∧ Int.gcd c d = 1 ∧ (d : ℝ) ≤ q ∧ |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * q) ∧
    0 ≤ A ∧ 0 ≤ B) ∧
  0 < ∑ h ∈ symBox (2 * A), mterm B ((h : ℝ) * ξ) ∧
  16 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ)))) <
    ((symBox (2 * A)).card : ℝ) * B ∧
  40 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ)))) <
    ((symBox A).card : ℝ) * ((symBox B).card : ℝ)

/-- Non-vacuity of B3 at the explicit instance `c = 1`, `d = 100`, `q = 100`, `ξ = 1/100`,
`A = 10⁴`, `B = 10⁶`. -/
def NonVac : Prop := NonVacAt 1 100 100 (1 / 100) 10000 1000000

end BoxB3
