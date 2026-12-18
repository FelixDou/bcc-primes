import RegDefs

/-!
# M1 of Main: the nonnegativity of `M_R`

the paper (sha256 306c6a03fb491f70...), line 676: the `0 ≤` of (eq:main), with `M_R` as
defined at line 669. RegDefs.lean is Core's frozen file, imported byte for byte
(sha256 cb2fcd4ea9c8d8120546fe2bd0b17f945d3266b68007031bb642064bdd46dc45). `Reg.moment` is used
exactly as defined there, with no new definition of it:
`Reg.moment D AAA R = (card Ω)⁻¹ * ∑ ω, star u_ω ⬝ᵥ ((A_ω * A_ωᴴ) ^ R *ᵥ u_ω)`,
the paper's `M_R = E_ω ⟨u_ω, (A_ω A_ω^*)^R u_ω⟩`, `E_ω` the uniform average over `Ω`.

Statements, four small setups and closed pins only; no proofs.
-/

namespace MainM1

open Matrix

/-- **M1** (line 676, the `0 ≤` of (eq:main); `M_R` as at line 669). For every setup `D`, every
complex matrix `AAA` on its states and every `R : ℕ` (`R = 0` included), `M_R` is a nonnegative
real: its imaginary part is `0` and its real part is `≥ 0`. There is no hypothesis on `D` (any `V`,
`V i ≤ 0` included; `State` may be empty), on `AAA` or on `R`. -/
def M1 : Prop :=
  ∀ (D : Reg.Setup) (AAA : Matrix (Reg.State D) (Reg.State D) ℂ) (R : ℕ),
    (Reg.moment D AAA R).im = 0 ∧ 0 ≤ (Reg.moment D AAA R).re

/-- One state and one point of `Ω`: `K = 1`, `J = 1`, the two sites of `Fin 2` in the one band,
one line at each site, one position (the root), `V = 1`. Then `C = ((1 ^ 2)⁻¹ * 2!) ^ (1/2) = √2`,
and every matrix on the one state is a scalar `c • 1`. -/
def one : Reg.Setup where
  K := 1
  J := 1
  S := Fin 2
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 1

/-- One state and two points of `Ω`: `K = 1`, `J = 0`, one site with the two lines of `Fin 2`, one
position (the root) whose line at the site is `0`, `V = 1`. Then `C = 1`, and `Π_ω` keeps the state
iff `ω` is the line `0`. -/
def two : Reg.Setup where
  K := 1
  J := 0
  S := Fin 1
  band := fun _ => 0
  L := fun _ => Fin 2
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 1

/-- The edge `V ≤ 0`: one site, one line, one position, `J = 0` and `V = -1`, so that `C` is the
`Real.sqrt` of `((-1) ^ 1)⁻¹ * 1! = -1`, which is `0`. -/
def negV : Reg.Setup where
  K := 1
  J := 0
  S := Fin 1
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => -1

/-- The edge of an empty `State`: the one band has one site and `J + 1 = 2`, so no `G` exists. -/
def noState : Reg.Setup where
  K := 1
  J := 1
  S := Fin 1
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 1

/-- Closed pins on the four setups.
* `one`: one state, one `ω`, `C = √2`, and `M_R = 2 * |c| ^ (2R)` for `AAA = c • 1` and every `R`
 (so `(A A^*)^R` with the conjugate transpose: `c = I` gives `2`, where `A A^T` would give `-2`;
 `R = 0` gives `⟨u, u⟩ = C ^ 2 = 2` for every `c`, `c = 0` included).
* `two`: `|Ω| = 2`, `C = 1`, and `M_1 = 1/2` for `AAA = 1`: the uniform average over `Ω` (the
 factor `(card Ω)⁻¹`) of `‖Π_ω u‖ ^ 2`, which is `1` at one `ω` and `0` at the other.
* `negV` (`V = -1`): `C = 0` and `M_R = 0` for every `AAA` and `R`.
* `noState`: no state, and `M_R = 0` for every `AAA` and `R`. -/
def Pins : Prop :=
  Fintype.card (Reg.State one) = 1 ∧ Fintype.card (Reg.Omega one) = 1 ∧
  Reg.C one = Real.sqrt 2 ∧
  (∀ (c : ℂ) (R : ℕ), Reg.moment one (c • 1) R = 2 * ((Complex.normSq c : ℝ) : ℂ) ^ R) ∧
  Reg.moment one (Complex.I • 1) 1 = 2 ∧
  Fintype.card (Reg.State two) = 1 ∧ Fintype.card (Reg.Omega two) = 2 ∧
  Reg.C two = 1 ∧ Reg.moment two 1 1 = 1 / 2 ∧
  Reg.C negV = 0 ∧
  (∀ (AAA : Matrix (Reg.State negV) (Reg.State negV) ℂ) (R : ℕ), Reg.moment negV AAA R = 0) ∧
  Fintype.card (Reg.State noState) = 0 ∧
  (∀ (AAA : Matrix (Reg.State noState) (Reg.State noState) ℂ) (R : ℕ),
    Reg.moment noState AAA R = 0)

/-- **M1NonVac**: the pins, and a setup in the paper's ranges (`K ≥ 1`, `J ≥ 1` and `V_i > 0`,
line 640), a matrix and `R ≥ 1` with `M_R ≠ 0`. -/
def M1NonVac : Prop :=
  Pins ∧
  ∃ (D : Reg.Setup) (AAA : Matrix (Reg.State D) (Reg.State D) ℂ) (R : ℕ),
    1 ≤ R ∧ 1 ≤ D.K ∧ 1 ≤ D.J ∧ (∀ i, 0 < D.V i) ∧ Reg.moment D AAA R ≠ 0

end MainM1
