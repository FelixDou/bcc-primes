import DirtyT3

/-!
# T3 of Dirty: non-vacuity with active separation (the paper lines 655, 800-808).
Imports `DirtyT3` (and through it `DirtyDefs`) by name; new statement only, no new definitions.

`T3NonVacSep` replaces `Dirty.T3NonVac` (DirtyT3.lean, node n24) as the non-vacuity target of T3 with
`I ≠ ∅`. `T3NonVac` allowed `f = 1`, `w_i = 0`, where the exceptional set of (4.15) may be every tuple,
so (eq:sep) need assert nothing at the witness. Here:
* `1 < f` (with `log f ≤ w_i`), the regime of the paper;
* every exceptional set `E` admissible for the witness state's `I` (the weight bound of `Test2`, written
 exactly as there) misses some tuple of `TfTuples X I`, so outside the `E` that `Good` provides
 (eq:sep) is asserted at some tuple;
* two omission products `D, D'` of the state and products `Z, Z'` from `ZTuples` with `DZ ≠ D'Z'`, so
 (eq:sep) at that tuple is asserted for at least two distinct values of `DZ`;
* `Good X k` (both tests) at the column state, and a nonzero weighted column sum of the paper's raw
 matrix `M^raw_{St,I}` with `good = Good X k`.
-/

namespace Dirty

open Reg Count

/-- Non-vacuity of T3 with `I ≠ ∅`, separation active: data satisfying every hypothesis of `RawF1`
(with `1 < f`) and `good = Good X k`; a quadruple `t` whose state is good; a nonempty `I` at which no
admissible exceptional set of (4.15) contains every tuple, and at which the state has two distinct values
of `DZ`; and a nonzero weighted column sum of `M^raw_{St,I}` at `t`. -/
def T3NonVacSep : Prop :=
  ∃ (X : Data) (k : Kern) (f v0 ηm ψm : ℝ),
    BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Vb X i) ∧ 1 < f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧
    ∃ (St I : Finset (Fin X.K)) (hI : I.Nonempty) (B : ℕ) (t : QuadB (setup X) B),
      Good X k t.1.1.1 ∧
      (∀ E ⊆ TfTuples X I,
        (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
            ≤ Real.exp (-(X.w (I.max' hI)) / 4) →
          ∃ x ∈ TfTuples X I, x ∉ E) ∧
      (∃ Dd Dd' : ℕ, IsOmission X (grp t.1.1.1) Dd ∧ IsOmission X (grp t.1.1.1) Dd' ∧
        ∃ y ∈ ZTuples X I (I.max' hI), ∃ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i) ∧
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kRaw X k)) St I B) t ≠ 0

end Dirty
