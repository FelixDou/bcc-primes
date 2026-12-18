import MvDefs

/-! Target shapes of MeanValue. Statements only. -/

namespace ArcsMV

/-- MV (lines 1062, 1111): the mean value theorem for Dirichlet polynomials, in the form
`∫_{T0}^{T0+T} |∑_{n ≤ N} a_n n^{it}|² dt ≤ (T + 4 N (1 + log N)) ∑ |a_n|²`. -/
def MV : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 T : ℝ), 0 ≤ T →
    (∫ t in T0..(T0 + T), ‖dpoly N a t‖ ^ 2) ≤
      (T + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- MVpts (line 1111): at points of `[T0, T0 + T]` with pairwise distances at least `1`,
`∑_r |∑_{n ≤ N} a_n n^{i t_r}|² ≤ (T + 1 + 4 N (1 + log N)) (1 + 2 log N) ∑ |a_n|²`. -/
def MVpts : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 T : ℝ) (pts : Finset ℝ), 0 ≤ T →
    (∀ t ∈ pts, T0 ≤ t ∧ t ≤ T0 + T) →
    (∀ t ∈ pts, ∀ t' ∈ pts, t ≠ t' → 1 ≤ |t - t'|) →
    (∑ t ∈ pts, ‖dpoly N a t‖ ^ 2) ≤
      (T + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- SparseCount (lem:sparse, first claim, lines 1104-1113): for large `x`, with `L = log x`, the number of
intervals `[n, n+1)` that meet `{t : |t| ≤ X L^B, |P_s(t+u)| > L^{-A_s}}` is at most
`exp((2 A_s + 2) L / C_♭)`, uniformly in `u`, `Pset ⊂ [P, 2P)` and `|v_p| ≤ 1`, when `2P ≥ L^{C_♭}`,
`log P ≤ L^ϑ` and `X ≤ cX x`. -/
def SparseCount : Prop :=
  ∀ (As B ϑ Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 1 ≤ Cflat → 0 < cX →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X P u : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (S : Finset ℤ),
        0 < X → X ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
        (∀ p : ℕ, ‖v p‖ ≤ 1) →
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) →
        (S.card : ℝ) ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat)

end ArcsMV
