import PairDefs

/-!
# Frozen shared definitions for the decomposition of target P (the paper lines 1011-1024)

Imports the module's frozen `PairDefs` by name. Only definitions and one closed pin proposition
`EnginePairPlan.DefsPins`; no proofs.

Here `A` stands for the paper's `d_0 Y M` and `B` for `N'` (line 928), as in `RootDefs`.

* `ivlLen k A = d0 Y / A^2`: the length of the intervals for `P_2/P_1` (line 1013; the paper's
 `1/(d_0 Y M^2) = d_0 Y/(d_0 Y M)^2`).
* `ivl k A P = ⌊(P_2/P_1)/ivlLen k A⌋`: the index `j` of the interval `I_j = [j ℓ, (j+1) ℓ)` holding
 `P_2/P_1` (line 1013). Lean's `x/0 = 0` makes `ivl = 0` when `P_1 = 0` or `ivlLen = 0`; every statement
 that uses `ivl` assumes `0 < A`, and the box has `P_1 ≥ A`.
* `restr T f`: the restriction of `f` to the states whose position lies in the set `T` (line 1013: `f_j` for
 `T = I_j`, `h_j` for the union of the intervals that can interact with `I_j`).
* `nOver X A B T`: the number `#_T` of states over the positions in `T` (line 1015, `#_j`).
* `trOver X A B T M = ∑_{posA x ∈ T} Re M(x,x)`: the paper's `tr_j` for `M = (𝒜𝒜^*)^R` (line 1013).
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- The interval length `ℓ = d0 Y / A^2` (line 1013). -/
noncomputable def ivlLen (k : Kern) (A : ℝ) : ℝ := k.d0 * k.Y / A ^ 2

/-- The index `j` of the interval `[j ℓ, (j+1) ℓ)` that contains `P_2/P_1` (line 1013). -/
noncomputable def ivl (k : Kern) (A : ℝ) (P : Vec) : ℤ :=
  ⌊((P.2 : ℝ) / (P.1 : ℝ)) / ivlLen k A⌋

open Classical in
/-- The restriction of `f` to the states over the positions in `T` (line 1013). -/
noncomputable def restr {X : Data} {A B : ℝ} (T : Set Vec) (f : AState X A B → ℂ) :
    AState X A B → ℂ :=
  fun x => if posA x ∈ T then f x else 0

open Classical in
/-- `#_T`, the number of states over the positions in `T` (line 1015). -/
noncomputable def nOver (X : Data) (A B : ℝ) (T : Set Vec) : ℕ :=
  (Finset.univ.filter (fun x : AState X A B => posA x ∈ T)).card

open Classical in
/-- `tr_T M = ∑_{posA x ∈ T} Re M(x,x)` (line 1013). -/
noncomputable def trOver (X : Data) (A B : ℝ) (T : Set Vec)
    (M : Matrix (AState X A B) (AState X A B) ℂ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), (M x x).re

/-- Closed pins.
(1) `ivlLen` at `d0 = 3`, `Y = 2`, `A = 6` is `1/6`.
(2) `ivl` there: `P = (4, 7)` has `P_2/P_1 = 7/4` and index `⌊10.5⌋ = 10`; `P = (4, -7)` has index
`⌊-10.5⌋ = -11` (floor, not truncation); `P = (7, 4)` has index `⌊24/7⌋ = 3` (the ratio is `P_2/P_1`).
(3) The junk values: `P_1 = 0` gives index `0`; `A = 0` gives `ivlLen = 0` and index `0`.
(4) `restr` is `f` for `T = univ` and `0` for `T = ∅`; `nOver` and `trOver` vanish for `T = ∅`, and
`nOver` for `T = univ` is the number of all states. -/
def DefsPins : Prop :=
  ivlLen ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 = 1 / 6 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 (4, 7) = 10 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 (4, -7) = -11 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 (7, 4) = 3 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 (0, 5) = 0 ∧
  ivlLen ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 0 = 0 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 0 (4, 7) = 0 ∧
  (∀ (X : Data) (A B : ℝ) (f : AState X A B → ℂ), restr Set.univ f = f) ∧
  (∀ (X : Data) (A B : ℝ) (f : AState X A B → ℂ), restr ∅ f = 0) ∧
  (∀ (X : Data) (A B : ℝ), nOver X A B ∅ = 0) ∧
  (∀ (X : Data) (A B : ℝ) (M : Matrix (AState X A B) (AState X A B) ℂ), trOver X A B ∅ M = 0) ∧
  (∀ (X : Data) (A B : ℝ), nOver X A B Set.univ = Fintype.card (AState X A B))

end EnginePairPlan
