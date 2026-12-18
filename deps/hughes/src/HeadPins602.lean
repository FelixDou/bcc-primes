import HeadDefs

/-!
# Pins for Headline (the paper lines 883-898). Statements only.

Imports the frozen `HeadDefs` by name. One band `{2, 3}`, `Y = 1`, `η(u) = u`, `ψ_1(u) = (2+u)/4`,
`L = 1`, `A0 = 1` (so `M_1 = [0,1)` and `∫_{M_ν} e(θn) dθ = 1_{n=0}`), `ν = -1`, `M = 1`, `N = 2`,
`ξ_2 = 1/2`, `ξ_3 = (1+i)/3`, `α_1 = 1`, `α_2 = i`, `β_2 = 1`, `β_3 = 1+i`, `β_4 = -1`.
The instance satisfies the hypotheses of `Split` (`|ν| = 1 < MN = 2`, supports `[M,2M]`, `[N,2N]`).
Values computed exactly by two independent programs (Python Fractions, PARI/GP). The fixture is a
conclusion of an existential, not an assumption.
-/

namespace EngineHeadPins602

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- All fields of the one-band fixture, including the unused position data. -/
def Fixture (X : Data) : Prop :=
  X.K = 1 ∧ X.J = 0 ∧ (∀ i, X.band i = {2, 3}) ∧ (∀ i, X.w i = 0) ∧
  X.ρ = 0 ∧ X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0, 1))

/-- `Y = 1`, `d_0 = 1`, `η(u) = u`, `ψ_1(u) = (2+u)/4`, `cmp = 0` (unused by `Hnu`). -/
noncomputable def kernel : Kern := ⟨1, 1, fun u => u, fun u => (2 + u) / 4, fun _ => 0⟩

noncomputable def xi (p : ℕ) : ℂ :=
  if p = 2 then 1 / 2 else if p = 3 then (1 + Complex.I) / 3 else 0

noncomputable def alpha (m : ℤ) : ℂ := if m = 1 then 1 else if m = 2 then Complex.I else 0

noncomputable def beta (s : ℤ) : ℂ :=
  if s = 2 then 1 else if s = 3 then 1 + Complex.I else if s = 4 then -1 else 0

/-- `rawQ` at `ν = -1`: one true instance and two false ones (the second has common quotient `h = 0`
although `bmk - ars = ν(a-b)`); `M_1 = [0,1)` at `L = A0 = Y = 1`, hence `cmpNu = 1_{n=0}`; and the four
sums of `HeadDefs` on the fixture, all non-zero. -/
def Pins : Prop :=
  rawQ (-1) 3 2 1 4 1 3 ∧ ¬ rawQ (-1) 2 3 1 1 1 1 ∧ ¬ rawQ (-1) 2 2 1 2 1 2 ∧
  M1 1 1 1 = Set.Ico 0 1 ∧
  (∀ n : ℤ, cmpNu 1 1 1 (-1) n = if n = 0 then 1 else 0) ∧
  ∃ X : Data, Fixture X ∧ (∀ i : Fin X.K, Vb X i = 5 / 6) ∧
    QXi X kernel (-1) 1 2 xi alpha beta = 72 / 25 ∧
    QMaj X kernel 1 1 (-1) 1 2 xi alpha beta = 72 / 5 - 36 / 25 * Complex.I ∧
    copSum X kernel 1 1 (-1) 1 2 xi alpha beta = -72 / 25 + 36 / 25 * Complex.I ∧
    gcdSum X kernel 1 1 (-1) 1 2 xi alpha beta = -216 / 25

end EngineHeadPins602
