import MvTargets

/-!
# lem:zetasum and the second claim of lem:sparse (ZetaSum; the paper lines 1085-1122). Definitions.

* `FordZeta`: the first inequality of [Ford, Theorem 1] (arXiv:1910.08209), verbatim:
 `|ζ(σ + it)| ≤ 76.2 t^{4.45 (1-σ)^{3/2}} log^{2/3} t` for `t ≥ 3`, `1/2 ≤ σ ≤ 1`. A named input, not proved here.
* `ZAt δ C0 c C x0`: the bound of lem:zetasum with explicit constants.
-/

namespace ArcsZS

open ArcsMV

/-- [Ford, Theorem 1], first inequality, verbatim (`A = 76.2`, `B = 4.45`). -/
def FordZeta : Prop :=
  ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      76.2 * t ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)

/-- lem:zetasum with explicit constants: for `x ≥ x0`, `N ≥ x^δ`, `1 ≤ |u| ≤ x^{C0}` and `N ≤ a`, `b ≤ 2N`,
`|∑_{a ≤ n ≤ b} n^{iu}| ≤ C (N/|u| + N^{1-c})`. -/
def ZAt (δ C0 c C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ N u a b : ℝ, x ^ δ ≤ N → 1 ≤ |u| → |u| ≤ x ^ C0 → N ≤ a → b ≤ 2 * N →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ C * (N / |u| + N ^ (1 - c))

end ArcsZS
