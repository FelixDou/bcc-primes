import ZsDefs

/-! Target shapes of ZetaSum. Statements only. -/

namespace ArcsZS

open ArcsMV

/-- lem:zetasum (lines 1085-1098): for fixed `δ, C0 > 0` there are `c > 0`, `C`, `x0` with `ZAt δ C0 c C x0`. -/
def ZBody : Prop :=
  ∀ δ C0 : ℝ, 0 < δ → 0 < C0 → ∃ c C x0 : ℝ, 0 < c ∧ ZAt δ C0 c C x0

/-- Z: lem:zetasum from Ford's theorem. -/
def Z : Prop := FordZeta → ZBody

/-- The second claim of lem:sparse (lines 1104-1107, 1117-1121), for any constants `cz, Cz, x1` of lem:zetasum
at `δ = 1/6`, `C0 = 2`, under `C_♭ ≥ 6 (2 A_s + 2)/cz`: for the family `S` of `SparseCount` and any points
`τ_n ∈ [n, n+1]`, `∑_{n ∈ S} |N_β(τ_n)|² ≤ K L^{2 C_β + 1}`, where `N_β(t) = N'^{-1} ∑_k β_k k^{it}`, `β` is
supported in `(N', 2N']`, `N' ≥ x^{1/6}` and `|β_k| ≤ L^{C_β}`. The character `χ'` is absorbed in `β`. -/
def S2Body : Prop :=
  ∀ (cz Cz x1 : ℝ), 0 < cz → ZAt (1 / 6) 2 cz Cz x1 →
  ∀ (As B ϑ Cb Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 0 ≤ Cb → 0 < cX →
    1 ≤ Cflat → 6 * (2 * As + 2) / cz ≤ Cflat →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X P u N' : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (β : ℕ → ℂ) (S : Finset ℤ) (τ : ℤ → ℝ),
        0 < X → X ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
        (∀ p : ℕ, ‖v p‖ ≤ 1) →
        x ^ (1 / 6 : ℝ) ≤ N' →
        (∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') →
        (∀ k : ℕ, ‖β k‖ ≤ Real.log x ^ Cb) →
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) →
        (∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n ≤ (n : ℝ) + 1) →
        (∑ n ∈ S, ‖((N' : ℂ))⁻¹ * dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) ≤ K * Real.log x ^ (2 * Cb + 1)

/-- S2: the second claim of lem:sparse from the closed first claim. -/
def S2 : Prop := SparseCount → S2Body

end ArcsZS
