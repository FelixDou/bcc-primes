import EngineDefs

/-!
# Target G of EngineDet: the per-list moment bound (the paper line 1008)

the paper (sha256 306c6a03fb491f70...). `EngineDefs` is this stage's frozen file of binding
definitions; it imports Core's `RegDefs` byte for byte (sha256 cb2fcd4e...). The objects
used here, all from those two files and none redefined:
* `Reg.Setup`, `State`, `grp`, `pos`, `Omega`, `PiOm`, `C`, `Aom`, `moment`, `RegBasis`, `bA`, `bu`,
 `PiB`, `MB`, `nu`, `IsG`, `LinesAgree`, `JoinedSupport`, `normSq`, `IsBound` (RegDefs);
* `uG D G` = the term of `bu` with list `G` (line 958: "u_G is the term of u with list G"),
 `uomG D ω G` = the term of `u_ω` (line 669) with list `G`, and
 `momentG D AAA R G = (card Ω)⁻¹ ∑_ω ⟨u_ω^{(G)}, (A_ω A_ω^*)^R u_ω^{(G)}⟩`, the per-list `M_R^{(G)}`
 (lines 958 and (eq:modelpath), line 979) (EngineDefs).

Statements, three small setups (`k0`, `noList`, `three`), one matrix (`Aoff`), one list (`G01`) and
closed pins only; no proofs.
-/

namespace EngineG

open Reg Matrix Engine

/-! ### Small setups for the pins -/

/-- The edge `K = 0`: no band, hence no site (`band : S → Fin 0`), one position. The only `G` is
`∅`, which meets each of the zero bands in `J + 1` sites, so it is a list. -/
def k0 : Setup where
  K := 0
  J := 0
  S := Fin 0
  band := fun p => p.elim0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ p => p.elim0
  V := fun i => i.elim0

/-- The edge of an empty filter: one band with one site and `J + 1 = 2`, so no `G` is a list. -/
def noList : Setup where
  K := 1
  J := 1
  S := Fin 1
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 1

/-- The non-vacuity setup: `K = 1`, `J = 1`, three sites in the one band, one line at each site,
one position (the root), `V = 3`. So the lists are the three 2-subsets, any two distinct lists are
joined, `|Ω| = 1`, `ν(p) = (3 * 1)⁻¹` sums to `1` over the band, and `C ^ 2 = (3 ^ 2)⁻¹ * 2! = 2/9`. -/
def three : Setup where
  K := 1
  J := 1
  S := Fin 3
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 3

/-- `AAA = 1` off the diagonal and `0` on it, on the three states of `three`. -/
def Aoff : Matrix (State three) (State three) ℂ := fun s t => if s = t then 0 else 1

/-- The list `{0, 1}` of `three`. -/
def G01 : Finset three.S := ({0, 1} : Finset (Fin 3))

/-! ### Pins -/

/-- Closed pins for the edges of `G`.
* (i) A set `G` that is not a list (`¬ IsG D G`; no state has it): `u_G = 0`, `u_ω^{(G)} = 0` for
 every `ω`, and `M_R^{(G)} = 0` for every `AAA` and `R`, so both sides of (a) are `0`.
* (ii) `R = 0`: `(A_ω A_ω^*)^0 = 1`, so `M_0^{(G)}` is the average of `⟨u_ω^{(G)}, u_ω^{(G)}⟩`, for
 every `AAA`.
* (iii) `K = 0` (`k0`): the filter of lists is `{∅}`, `u_∅ = bu` and `M_R^{(∅)} = M_R` for all `AAA`
 and `R`.
* (iv) Empty filter (`noList`): no `G` is a list, so the sum in (c) is empty.
* (v) Values on `three`: `|Ω| = 1`, `C ^ 2 = 2/9`, three lists, and `M_1^{(G01)} = 4/9` for
 `AAA = i • Aoff` (`C ^ 2 * ∑_t |AAA(s,t)|^2 = 2/9 * 2`; the conjugate transpose: `A A^T` would give
 `-4/9`). -/
def GPins : Prop :=
  (∀ (D : Setup) (G : Finset D.S), ¬ IsG D G →
      uG D G = 0 ∧ (∀ ω : Omega D, uomG D ω G = 0) ∧
      ∀ (AAA : Matrix (State D) (State D) ℂ) (R : ℕ), momentG D AAA R G = 0) ∧
  (∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (G : Finset D.S),
      momentG D AAA 0 G =
        (Fintype.card (Omega D) : ℂ)⁻¹ * ∑ ω : Omega D, star (uomG D ω G) ⬝ᵥ uomG D ω G) ∧
  Finset.univ.filter (IsG k0) = {∅} ∧ uG k0 ∅ = bu k0 ∧
  (∀ (AAA : Matrix (State k0) (State k0) ℂ) (R : ℕ), momentG k0 AAA R ∅ = moment k0 AAA R) ∧
  Finset.univ.filter (IsG noList) = ∅ ∧
  Fintype.card (Omega three) = 1 ∧ C three ^ 2 = 2 / 9 ∧
  (Finset.univ.filter (IsG three)).card = 3 ∧
  momentG three (Complex.I • Aoff) 1 G01 = 4 / 9

/-! ### Target G -/

/-- **G** (line 1008, with `M_R^{(G)}` and `u_G` as at line 958). For every setup `D`:
the pin `∑_{G list} u_G = bu` (line 958, `u = ∑_G u_G`); and for every `AAA` with the hypotheses of
Core's `Reg.Root` (`LinesAgree`, line 701; `JoinedSupport`, line 665; `V_i ≥ 0` and
`∑_{p ∈ P_i} ν_i(p) ≤ 1`, line 640), every `R : ℕ` and every family `c_{St,I}` of bounds of
`M_B^{St,I}` at `B = K R` ((eq:B), line 715; (eq:liftnorm), line 729):
* (a) for every `G : Finset D.S`, `M_R^{(G)} = ⟨u_G, (A A^*)^R u_G⟩` (the per-list vacuum identity);
* (b) for every `G`, `M_R^{(G)}` is a nonnegative real;
* (c) `∑_{G list} Re M_R^{(G)} ≤ (∑_{St,I} c_{St,I})^{2R}` (line 1008: `M_R^{(G)} ≤ ‖u_G‖² ‖Π_B A Π_B‖^{2R}`,
 `∑_G ‖u_G‖² = ‖u‖² ≤ 1`, and (eq:submult), (eq:liftnorm)).
The bound variable `G` of (a), (b), (c) and of the pin ranges over `Finset D.S`; in the sums it
ranges over the lists (`IsG D G`, line 655). -/
def G : Prop :=
  ∀ D : Setup,
    (∑ G ∈ Finset.univ.filter (IsG D), uG D G) = bu D ∧
    ∀ (AAA : Matrix (State D) (State D) ℂ), LinesAgree D AAA → JoinedSupport D AAA →
      (∀ i, 0 ≤ D.V i) →
      (∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p ≤ 1) →
      ∀ (R : ℕ) (c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ),
        (∀ St I, IsBound (MB D AAA St I (D.K * R)) (c St I)) →
        (∀ G : Finset D.S,
            momentG D AAA R G = star (uG D G) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ uG D G)) ∧
        (∀ G : Finset D.S, (momentG D AAA R G).im = 0 ∧ 0 ≤ (momentG D AAA R G).re) ∧
        (∑ G ∈ Finset.univ.filter (IsG D), (momentG D AAA R G).re) ≤ (∑ St, ∑ I, c St I) ^ (2 * R)

/-- **GNonVac**: a setup in the paper's ranges (`K ≥ 1`, `J ≥ 1`, `V_i > 0`, line 640) and data
satisfying every hypothesis of `G`, with `R ≥ 1`, and a list `G` with `M_R^{(G)} ≠ 0`. -/
def GNonVac : Prop :=
  ∃ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (R : ℕ)
    (c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ) (G : Finset D.S),
    1 ≤ D.K ∧ 1 ≤ D.J ∧ (∀ i, 0 < D.V i) ∧
    LinesAgree D AAA ∧ JoinedSupport D AAA ∧ (∀ i, 0 ≤ D.V i) ∧
    (∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p ≤ 1) ∧
    1 ≤ R ∧ (∀ St I, IsBound (MB D AAA St I (D.K * R)) (c St I)) ∧
    IsG D G ∧ momentG D AAA R G ≠ 0

end EngineG
