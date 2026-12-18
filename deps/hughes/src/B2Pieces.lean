import BoxB2

/-!
# Pieces of B2Col (Box), frozen statements

Imports the frozen `BoxB2` (sha256 c3143818...) by name, and through it `DirtyT4`, `DirtyDefs`,
`DirtyGen`, `RegDefs` and `CountDefs`. No new definitions and no proofs: every object below is a frozen
definition of those files, written out in place.

Plan of B2Col (the paper line 810, "If I ≠ ∅"; PRICING.md; COUNT_PROOF.md; node n28). Fix the column
`t = (z', G', E', λ')`. A row `s` with a nonzero entry is joined to `t`, so it has a key: its omission tuple
`a` (the sites of `G' \ G`, one in each band, all in `G'`) and its arrival tuple `b` (the sites of `G \ G'`,
one in each band).
* `ColReduce` (piece c): `colW(t) ≤ H · N0 · W(t)`, where `H` bounds `|Ψ^comp|`, `N0` bounds every line
 count of `CountLine`'s form at primes `p ≥ f`, and `W(t)` is the total key weight
 `∑_{(a,b)} [b_i ∈ E' for all i ∈ I] (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏_{i∉I} ν(b_i)`.
* `CountLine` (piece a, n28 in Lean form): each line count is at most
 `8 (Ct+16)² Y/p + 2 (Ct+16) Y^{0.8} + 1`.
* `WeightBound` (piece b): `W(t) ≤ B^K max(1, v0⁻¹)^K` when `|E'| ≤ B` and `I ≠ ∅`. This contains the
 omission average (`(J+1)^K` omission tuples, each of weight `(J+1)^{-K}`) and the arrival sum
 (`≤ B / V_i` for `i ∈ I`, `≤ 1` for `i ∉ I`).
B2Col follows from the three with `H = Cc L^{3A0}/Y`, `T = Ct Y`,
`N0 = 8 (Ct+16)² Y (f⁻¹ + Y^{-0.1})`, by real arithmetic only.
-/

namespace B2Pieces

open Reg Count Dirty

open Classical in
/-- Piece (a): the count lemma n28 in Lean form (the paper line 810; PRICING.md item 4; COUNT_PROOF.md).
Let `z_*` be a position of `X.Zz` with its chosen companion, so `r_z X.W z_* = τ(w_{z_*})/τ(z_*)`. Let
`D ≥ 1` and `p` be naturals with `p` prime and `p ∤ D`, and let `Y ≥ 1`, `Ct ≥ 0` be reals. If the
fixed-`D` clause of the first test (4.14) holds at `r_z` (`‖ℓ D r_z‖ > Y^{-0.7}` for `1 ≤ ℓ ≤ Y^{0.2}`), then
for every `λ ∈ P^1(F_p)` (in the `lineP` chart)
`#{z ∈ Zz : D ∣ det(z_*, z), |det(z_*, z)/D| ≤ Ct Y, [z]_p = λ} ≤ 8 (Ct+16)² Y/p + 2 (Ct+16) Y^{0.8} + 1`. -/
def CountLine : Prop :=
  ∀ (X : Data) (zs : X.Zz.Pos) (Dd p : ℕ) (Y Ct : ℝ) (lam : Option (ZMod p)),
    1 ≤ Dd → 1 ≤ Y → 0 ≤ Ct → p.Prime → ¬ p ∣ Dd →
    (∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ Y ^ (0.2 : ℝ) →
      Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs)) →
    (((X.Zz.points.filter (fun z => (Dd : ℤ) ∣ det zs.1 z ∧
        |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ Ct * Y ∧ lineP p z = lam)).card : ℕ) : ℝ) ≤
      8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1

open Classical in
/-- Piece (b): the weight bound with the omission average (the paper line 784; PRICING.md item 5).
For a state `t`, a set `E` of at most `B` sites, `I ≠ ∅` and `0 < v0 ≤ V_i` for every band: the total key
weight, summed over omission tuples `a` (one site of `G_t` in each band) and arrival tuples `b` (one site in
each band), of `(J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏_{i∉I} ν(b_i)` when `b_i ∈ E` for every `i ∈ I`, and `0` otherwise,
is at most `B^K max(1, v0⁻¹)^K`. -/
def WeightBound : Prop :=
  ∀ (X : Data) (v0 : ℝ) (B : ℕ) (I : Finset (Fin X.K)) (E : Finset (setup X).S)
    (t : State (setup X)),
    0 < v0 → (∀ i, v0 ≤ Vb X i) → E.card ≤ B → I.Nonempty →
    (∑ c : ((i : Fin X.K) → {p : (setup X).S // p ∈ grp t ∧ (setup X).band p = i}) ×
        ((i : Fin X.K) → {p : (setup X).S // (setup X).band p = i}),
      if ∀ i ∈ I, (c.2 i).1 ∈ E then
        (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) (c.2 i).1
      else 0) ≤
      (B : ℝ) ^ X.K * (max 1 v0⁻¹) ^ X.K

open Classical in
/-- Piece (c): the weighted column sum of the comparison matrix reduced to line counts and key weights
(the paper lines 655, 661, 722-728, 777-784, 810; PRICING.md items 1-3). For every goodness predicate
implying the first test: if `|Ψ^comp| ≤ H` and `Ψ^comp ≠ 0 → |det(z,z')/D| ≤ T` everywhere, and `N0 ≥ 0`
bounds every line count `#{z ∈ Zz : D ∣ det(z_*, z), |det(z_*, z)/D| ≤ T, [z]_p = λ}` at a position `z_*`, a
natural `D ≥ 1` and a prime `p ∤ D` with `f ≤ p` for which the fixed-`D` clause of the first test holds at
`r_{z_*}`, then for `I ≠ ∅` and every column `t`, `colW(t) ≤ H · N0 · W(t)` with `W(t)` the total key weight
of `WeightBound` at the state of `t` and `E = E_t` (the excited set of `t`). Only `BandHyp` and
`log f ≤ w_i` are used about the bands: they give `p ∤ D` and `f ≤ p` for `p = b_{i_*}`, `i_* ∈ I`. -/
def ColReduce : Prop :=
  ∀ (X : Data) (k : Kern) (good : State (setup X) → Prop) (f H T N0 : ℝ),
    BandHyp X → (∀ i, Real.log f ≤ X.w i) → (∀ s, good s → Test1 X k s) → 0 ≤ N0 →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ H) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ T) →
    (∀ (zs : X.Zz.Pos) (Dd p : ℕ) (lam : Option (ZMod p)),
      1 ≤ Dd → p.Prime → ¬ p ∣ Dd → f ≤ p →
      (∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
        k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs)) →
      (((X.Zz.points.filter (fun z => (Dd : ℤ) ∣ det zs.1 z ∧
          |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ T ∧ lineP p z = lam)).card : ℕ) : ℝ) ≤ N0) →
    ∀ (B : ℕ) (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) B,
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) t ≤
        H * N0 *
          ∑ c : ((i : Fin X.K) → {p : (setup X).S // p ∈ grp t.1.1.1 ∧ (setup X).band p = i}) ×
              ((i : Fin X.K) → {p : (setup X).S // (setup X).band p = i}),
            if ∀ i ∈ I, (c.2 i).1 ∈ exc t.1 then
              (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
                ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) (c.2 i).1
            else 0

end B2Pieces
