import Mathlib

/-!
# Dirichlet polynomials (MeanValue; the paper lines 1062-1065, 1102-1113). Definitions only.

`dpoly N a t = ∑_{1 ≤ n ≤ N} a_n n^{it}`, with `n^{it}` the complex power `(n : ℂ) ^ ((t : ℂ) * Complex.I)`.
`Ps P Pset v t = P^{-1} ∑_{p ∈ Pset} v_p p^{it}` is the prime polynomial of lem:sparse; the character `χ(p)` of
the paper is absorbed in `v_p` (only `|v_p χ(p)| ≤ 1` is used).
-/

namespace ArcsMV

/-- `∑_{1 ≤ n ≤ N} a_n n^{it}`. -/
noncomputable def dpoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((t : ℂ) * Complex.I)

/-- `P^{-1} ∑_{p ∈ Pset} v_p p^{it}` (lem:sparse). -/
noncomputable def Ps (P : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)

end ArcsMV
