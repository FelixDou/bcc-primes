import RegDefs

/-!
# T3 (the register chain, the paper lines 709-731), frozen statements. Imports `RegDefs` by name.
The operator norm appears through `IsBound M c` (`‖M x‖ ≤ c ‖x‖` for all `x`, `c ≥ 0`); since the
operator norm is the least such `c` and the right-hand sides are monotone in `c`, each statement below
is equivalent to the paper's statement with `‖·‖` in place of `c`.
-/

namespace Reg

open Matrix

/-- (eq:split), line 711: `bold A = ∑_{St, I ⊆ {1..K}} bold A^{St,I}` when `AAA` vanishes off joined
pairs (line 665). -/
def Split : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), JoinedSupport D AAA →
    bA D AAA = ∑ St : Finset (Fin D.K), ∑ I : Finset (Fin D.K), ASI D AAA St I

/-- Line 713: `bold A` and `bold A^*` raise the number of excited registers by at most `K`:
`Π_{B+K} X Π_B = X Π_B` for `X = bold A, bold A^*` and every `B`. -/
def Raise : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), JoinedSupport D AAA → ∀ B : ℕ,
    PiB D (B + D.K) * bA D AAA * PiB D B = bA D AAA * PiB D B ∧
    PiB D (B + D.K) * (bA D AAA)ᴴ * PiB D B = (bA D AAA)ᴴ * PiB D B

/-- (eq:submult) with (eq:B), lines 713-719, on the register side: for `B ≥ K R`,
(i) `|⟨u,(A A^*)^R u⟩| ≤ ‖u‖² c^{2R}` for every bound `c` of `Π_B A Π_B`;
(ii) if `c_{St,I}` bounds `Π_B A^{St,I} Π_B` for each `St, I`, then `∑ c_{St,I}` bounds `Π_B A Π_B`. -/
def Submult : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), JoinedSupport D AAA →
    ∀ R B : ℕ, D.K * R ≤ B →
      (∀ c : ℝ, IsBound (PiB D B * bA D AAA * PiB D B) c →
        ‖star (bu D) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ bu D)‖ ≤ normSq (bu D) * c ^ (2 * R)) ∧
      (∀ c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ,
        (∀ St I, IsBound (PiB D B * ASI D AAA St I * PiB D B) (c St I)) →
        IsBound (PiB D B * bA D AAA * PiB D B) (∑ St, ∑ I, c St I))

/-- The line-basis lift, lines 722-728: `bold A^{St,I} = ι bold M^{St,I} ι^*` for every `St, I`, and
`ι ι^* = 1` (so `ι^*` is an isometry). No hypothesis on `AAA`. -/
def Lift : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ),
    (∀ St I : Finset (Fin D.K), ASI D AAA St I = iota D * MSI D AAA St I * (iota D)ᴴ) ∧
    iota D * (iota D)ᴴ = 1

/-- `ι` maps the quadruple `(z,G,E,λ)` into the sector `E`: `Π_B ι = ι F_B` for every `B`. -/
def LiftGrading : Prop :=
  ∀ (D : Setup) (B : ℕ), PiB D B * iota D = iota D * FB D B

/-- (eq:liftnorm), line 730: `‖Π_B A^{St,I} Π_B‖ ≤ ‖M_B^{St,I}‖`, in the form: every bound of
`M_B^{St,I}` bounds `Π_B A^{St,I} Π_B`. No hypothesis on `AAA`. -/
def LiftNorm : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) (B : ℕ) (c : ℝ),
    IsBound (MB D AAA St I B) c → IsBound (PiB D B * ASI D AAA St I * PiB D B) c

/-- T3 root: `M_R ≤ (∑_{St,I} ‖M_B^{St,I}‖)^{2R}` with `B = K R` (lines 715-731), stated as
`|M_R| ≤ (∑ c_{St,I})^{2R}` for every family of bounds `c_{St,I}` of `M_B^{St,I}`. Hypotheses: those of
T2 (`LinesAgree`, `V_i ≥ 0`, `∑_{p∈P_i} ν_i(p) ≤ 1`) and `JoinedSupport` (line 665). -/
def Root : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), LinesAgree D AAA → JoinedSupport D AAA →
    (∀ i, 0 ≤ D.V i) →
    (∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p ≤ 1) →
    ∀ (R : ℕ) (c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ),
      (∀ St I, IsBound (MB D AAA St I (D.K * R)) (c St I)) →
      ‖moment D AAA R‖ ≤ (∑ St, ∑ I, c St I) ^ (2 * R)

end Reg
