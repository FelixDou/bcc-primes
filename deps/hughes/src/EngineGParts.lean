import EngineDefs

/-!
# Pieces of target G (EngineDet), for a proof of `EngineG.G` through `pg lean --uses`

Each piece is a separately frozen lemma. None is a target; together with Core's
`Reg.LiftNorm` (RegChain.lean) and `Reg.VacuumNorm` (RegVacuum.lean), re-filed byte for byte, they
give `EngineG.G`. Statements only; no proofs.
-/

namespace EngineGParts

open Reg Matrix Engine

/-- **VacG**, the per-list vacuum identity (lem:vacuum, lines 696-704, per list as used at line 979,
"as in Lemma lem:vacuum"): under `LinesAgree` (line 701) alone, for every `R` and every
`G : Finset D.S` (a list or not), `M_R^{(G)} = ⟨u_G, (A A^*)^R u_G⟩`. -/
def VacG : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), LinesAgree D AAA →
    ∀ (R : ℕ) (G : Finset D.S),
      momentG D AAA R G = star (uG D G) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ uG D G)

/-- **SectorG** (line 1008, "the start vector lies in the sector `E = ∅`"): `Π_0 u_G = u_G` for
every setup and every `G`. -/
def SectorG : Prop :=
  ∀ (D : Setup) (G : Finset D.S), PiB D 0 *ᵥ uG D G = uG D G

/-- **SplitG** (line 1008, `∑_G ‖u_G‖² = ‖u‖²`): the vectors of the lists add up to `bu`, and so do
their squared norms. -/
def SplitG : Prop :=
  ∀ D : Setup,
    (∑ G ∈ Finset.univ.filter (IsG D), uG D G) = bu D ∧
    (∑ G ∈ Finset.univ.filter (IsG D), normSq (uG D G)) = normSq (bu D)

/-- **SubmultSector** ((eq:submult) with (eq:B), lines 713-719, for every start vector in the
sector `E = ∅`, as line 1008 uses it): Core's `Reg.Submult` with `bu` replaced by any `u`
with `Π_0 u = u`. (i) `|⟨u,(A A^*)^R u⟩| ≤ ‖u‖² c^{2R}` for every bound `c` of `Π_B A Π_B`, when
`K R ≤ B`; (ii) bounds of the `Π_B A^{St,I} Π_B` add up to a bound of `Π_B A Π_B`. -/
def SubmultSector : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), JoinedSupport D AAA →
    ∀ R B : ℕ, D.K * R ≤ B →
      (∀ u : RegBasis D → ℂ, PiB D 0 *ᵥ u = u →
        ∀ c : ℝ, IsBound (PiB D B * bA D AAA * PiB D B) c →
          ‖star u ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ u)‖ ≤ normSq u * c ^ (2 * R)) ∧
      (∀ c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ,
        (∀ St I, IsBound (PiB D B * ASI D AAA St I * PiB D B) (c St I)) →
        IsBound (PiB D B * bA D AAA * PiB D B) (∑ St, ∑ I, c St I))

end EngineGParts
