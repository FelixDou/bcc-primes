import DirtyGen

/-!
# T2 of Dirty (the paper lines 776-784), frozen statements. Imports `DirtyGen` by name.

Every statement is for every `Reg.Setup`, so it holds in particular for the paper's instance, whose matrices
are `Reg.MB D (Dirty.AAAof D good Ψ) St I B` (and the raw and comparison matrices are the same with `Ψ`
replaced by its raw or comparison part). The operator norm enters through `Reg.IsBound`, as in `Reg.Root`.
-/

namespace Dirty

open Reg Matrix

/-- (eq:schur), line 777, the weighted Schur test with the weight `g` of line 776 (`gw`), for every matrix on
`𝔅_B` (in particular `M_B^{St,I}`, `M^raw`, `M^comp`): if every weighted column sum is `≤ cF` and every
weighted row sum is `≤ cBk`, then `‖M‖ ≤ √(cF·cBk)`. With `cF = F`, `cBk = Bk` this is `‖M‖² ≤ F·Bk`. -/
def Schur : Prop :=
  ∀ (D : Setup) (B : ℕ) (M : Matrix (QuadB D B) (QuadB D B) ℂ) (cF cBk : ℝ),
    (∀ t, colW D M t ≤ cF) → (∀ s, rowW D M s ≤ cBk) → IsBound M (Real.sqrt (cF * cBk))

open Classical in
/-- (eq:summands), F part, lines 780-782: for `AAA` of the form (eq:A) and `V_i ≥ 0`, the weighted entry
`|M^{St,I}(s,t)| g(s)/g(t)` equals `|Ψ| ∏_i (J+1)^{-1} ∏_{i∈I} V_i^{-1} ∏_{i∉I} ν_i(b_i)` when the pair is
joined, both states are good and the lift conditions of (eq:lift) hold, and `0` otherwise. The `b_i`,
`i ∉ I`, are the sites of `G \ G'` whose band is not in `I`. -/
def SummandsF : Prop :=
  ∀ (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ), (∀ i, 0 ≤ D.V i) →
    ∀ (St I : Finset (Fin D.K)) (q q' : Quad D),
      ‖MSI D (AAAof D good κ) St I q q'‖ * (gw D q / gw D q') =
        if Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q' then
          ‖κ q.1.1 q'.1.1‖ * (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ I, (D.V i)⁻¹) *
            ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I), nu D p
        else 0

open Classical in
/-- (eq:summands), Bk part (line 782, mirror): `|M^{St,I}(s,t)| g(t)/g(s)` equals
`|Ψ| ∏_i (J+1)^{-1} ∏_{i∈St} V_i^{-1} ∏_{i∉St} ν_i(a_i)` under the same conditions, `0` otherwise. The
`a_i`, `i ∉ St`, are the sites of `G' \ G` whose band is not in `St`. -/
def SummandsBk : Prop :=
  ∀ (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ), (∀ i, 0 ≤ D.V i) →
    ∀ (St I : Finset (Fin D.K)) (q q' : Quad D),
      ‖MSI D (AAAof D good κ) St I q q'‖ * (gw D q' / gw D q) =
        if Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q' then
          ‖κ q.1.1 q'.1.1‖ * (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ St, (D.V i)⁻¹) *
            ∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St), nu D p
        else 0

/-- Line 784, "these data determine s": for a fixed column `q' = (z',G',E',λ')`, two rows `q₁, q₂` with
nonzero entries in `M^{St,I}` that have the same position `z`, the same omitted sites `G' \ G` (the `a_i`)
and the same arriving sites `G \ G'` (the `b_i`) are equal. No hypothesis on `AAA`. -/
def DetS : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) (q₁ q₂ q' : Quad D),
    MSI D AAA St I q₁ q' ≠ 0 → MSI D AAA St I q₂ q' ≠ 0 →
    pos q₁.1.1 = pos q₂.1.1 → grp q'.1.1 \ grp q₁.1.1 = grp q'.1.1 \ grp q₂.1.1 →
    grp q₁.1.1 \ grp q'.1.1 = grp q₂.1.1 \ grp q'.1.1 → q₁ = q₂

/-- Line 784, mirror ("the sum for Bk is the mirror image"): for a fixed row `q`, two columns with nonzero
entries, the same position `z'`, the same omitted sites `G \ G'` and the same arriving sites `G' \ G` are
equal. No hypothesis on `AAA`. -/
def DetT : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) (q t₁ t₂ : Quad D),
    MSI D AAA St I q t₁ ≠ 0 → MSI D AAA St I q t₂ ≠ 0 →
    pos t₁.1.1 = pos t₂.1.1 → grp q.1.1 \ grp t₁.1.1 = grp q.1.1 \ grp t₂.1.1 →
    grp t₁.1.1 \ grp q.1.1 = grp t₂.1.1 \ grp q.1.1 → t₁ = t₂

/-- T2 root: the Schur test, both summand identities and both "data determine" claims. -/
def T2 : Prop := Schur ∧ SummandsF ∧ SummandsBk ∧ DetS ∧ DetT

/-- Non-vacuity of T2 on `Reg.tiny` (`K = 1`, `J = 0`, `V = 1`): with every state good and kernel `1`,
the dirty matrix `M_1^{∅,I}` with `I = {0}` (all bands) has a nonzero entry, `V ≥ 0` holds, and the weighted F-summand of that entry
is nonzero. (The paper's instance is exhibited with T3.) -/
def T2NonVac : Prop :=
  (∀ i, 0 ≤ tiny.V i) ∧
  ∃ q q' : QuadB tiny 1,
    MB tiny (AAAof tiny (fun _ => True) (fun _ _ => 1)) ∅ Finset.univ 1 q q' ≠ 0 ∧
    ‖MB tiny (AAAof tiny (fun _ => True) (fun _ _ => 1)) ∅ Finset.univ 1 q q'‖ * (gw tiny q.1 / gw tiny q'.1) ≠ 0

end Dirty
