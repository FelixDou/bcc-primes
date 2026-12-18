import ZsTargets

/-! Non-vacuity of lem:sparse at every saving (Mellin, carried from ZetaSum). Statement only.

ZetaSum exhibited the hypotheses of `S2Body` other than `ZAt` at `cz = 1/2` only (its node NonVacS2). The
saving its proof of `Z` delivers at `δ = 1/6`, `C0 = 2` is `c = η/8 = 1/540800`, which forces `C_♭ ≥ 6(2A_s+2)/c`.
`NonVacS2All` asks for an instance at every `cz ∈ (0,1)`, every `A_s > 0` and every admissible `C_♭`. Since `ZAt` at
a saving `c` implies it at every smaller saving, this covers whatever saving is used. The body is that of NonVacS2. -/

namespace ArcsNV

open ArcsMV

def NonVacS2All : Prop :=
  ∀ (cz As Cflat : ℝ), 0 < cz → cz < 1 → 0 < As → 1 ≤ Cflat → 6 * (2 * As + 2) / cz ≤ Cflat →
  ∃ (B ϑ Cb cX : ℝ), 0 < B ∧ 0 < ϑ ∧ ϑ < 1 ∧ 0 ≤ Cb ∧ 0 < cX ∧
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

end ArcsNV
