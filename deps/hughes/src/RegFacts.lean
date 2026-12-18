import Mathlib

/-!
# Facts by which the paper's data satisfies the hypotheses of the T2/T3 statements (the paper).
Frozen statements only; no proofs. `[z]_p` is Mathlib's projectivization of `(ZMod p)^2`.
-/

namespace RegFacts

/-- Line 701 (with lines 644, 661): if `z, z'` are primitive and `D = ∏_{q ∈ Q} q` divides
`det(z, z')` for a finite set `Q` of primes, then `z, z'` reduce to nonzero vectors mod each `q ∈ Q`
and have the same line `[z]_q = [z']_q` in `P^1(F_q)`. -/
def LinesFact : Prop :=
  ∀ (Q : Finset ℕ), (∀ q ∈ Q, q.Prime) →
    ∀ z z' : Fin 2 → ℤ, IsCoprime (z 0) (z 1) → IsCoprime (z' 0) (z' 1) →
      (∏ q ∈ Q, (q : ℤ)) ∣ z 0 * z' 1 - z 1 * z' 0 →
      ∀ q ∈ Q, ∀ [Fact q.Prime],
        ∃ (hz : (fun i => (z i : ZMod q)) ≠ 0) (hz' : (fun i => (z' i : ZMod q)) ≠ 0),
          Projectivization.mk (ZMod q) (fun i => (z i : ZMod q)) hz =
            Projectivization.mk (ZMod q) (fun i => (z' i : ZMod q)) hz'

/-- `|P^1(F_p)| = p + 1` (line 685): the paper's `p+1` is `n_p = card (L p)`. -/
def CardFact : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Nat.card (Projectivization (ZMod p) (Fin 2 → ZMod p)) = p + 1

/-- Line 640: with `V = ∑_{p ∈ P} 1/p` over a finite set of primes, `V ≥ 0` and
`∑_{p ∈ P} ν(p) ≤ 1` for `ν(p) = (V (p+1))^{-1}`. -/
def NuFact : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
    0 ≤ ∑ p ∈ P, (1 / (p : ℝ)) ∧
    ∑ p ∈ P, ((∑ q ∈ P, (1 / (q : ℝ))) * ((p : ℝ) + 1))⁻¹ ≤ 1

/-- Line 640: the bands `P_i = {p : e^{w_i} < p ≤ e^{c w_i}}` are pairwise disjoint when `c ≥ 1`,
`w_i > 0` and `w_{i+1} > c w_i`. -/
def BandsFact : Prop :=
  ∀ (K : ℕ) (c : ℝ) (w : Fin K → ℝ), 1 ≤ c → (∀ i, 0 < w i) →
    (∀ i j : Fin K, i.val + 1 = j.val → c * w i < w j) →
    ∀ i j : Fin K, i ≠ j → ∀ x : ℝ,
      ¬ ((Real.exp (w i) < x ∧ x ≤ Real.exp (c * w i)) ∧ (Real.exp (w j) < x ∧ x ≤ Real.exp (c * w j)))

end RegFacts
