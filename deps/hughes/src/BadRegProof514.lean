import RootEdgeBadRegularity487

/-! Proof of the frozen E leaf `RootEdge487.BadRegularity` (node n96,
RootEdgeBadRegularity487.lean, sha256 5f1c4d80...). Proof only: every definition is imported.

`bad X k G r = ¬ (Test1r X k G r ∧ Test2r X G r)`. Every condition on `r` inside `Test1r` and
`Test2r` has the form `c < dZ (a * r)` or `c ≤ dZ (a * r)` with `a` an integer (a product of
naturals, or a difference of naturals times a natural), under countably many quantifiers whose
other premises do not mention `r`.
* Periodicity: `dZ (a * (r + n)) = dZ (a * r + a n) = dZ (a * r)` since `a n ∈ ℤ` and
 `round (x + m) = round x + m`.
* Measurability: `dZ x = |x - round x|` with `round x = ⌊x + 1/2⌋` is measurable, so each
 condition is measurable in `r`; countable `∀`, `∃`, `→`, `∧` and `¬` preserve measurability. -/

namespace BadRegProof514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

/-! ### Periodicity -/

lemma dZ_add_int (x : ℝ) (m : ℤ) : dZ (x + m) = dZ x := by
  unfold dZ
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

lemma dZ_mul_shift (c : ℤ) (r : ℝ) (n : ℤ) : dZ ((c : ℝ) * (r + n)) = dZ ((c : ℝ) * r) := by
  have h : (c : ℝ) * (r + n) = (c : ℝ) * r + ((c * n : ℤ) : ℝ) := by push_cast; ring
  rw [h, dZ_add_int]

/-- The multiplier of `Test1r`: `ℓ * Dd`, two naturals. -/
lemma dZ_shift_nat (a b : ℕ) (r : ℝ) (n : ℤ) :
    dZ ((a : ℝ) * (b : ℝ) * (r + n)) = dZ ((a : ℝ) * (b : ℝ) * r) := by
  have h := dZ_mul_shift ((a : ℤ) * (b : ℤ)) r n
  push_cast at h
  exact h

/-- The multiplier of `Test2r`: the frozen cast is elaborated at the leaves, `(a - b) * m`. -/
lemma dZ_shift_leaf (a b : ℤ) (m : ℕ) (r : ℝ) (n : ℤ) :
    dZ (((a : ℝ) - (b : ℝ)) * (m : ℝ) * (r + n)) = dZ (((a : ℝ) - (b : ℝ)) * (m : ℝ) * r) := by
  have h := dZ_mul_shift ((a - b) * (m : ℤ)) r n
  push_cast at h
  exact h

lemma test1r_shift (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) (n : ℤ) :
    Test1r X k G (r + n) ↔ Test1r X k G r := by
  unfold Test1r
  simp only [dZ_shift_nat]

lemma test2r_shift (X : Data) (G : Finset (Site X)) (r : ℝ) (n : ℤ) :
    Test2r X G (r + n) ↔ Test2r X G r := by
  unfold Test2r
  simp only [dZ_shift_leaf]

/-! ### Measurability -/

lemma measurable_dZ : Measurable dZ := by
  have h1 : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    have e : (fun x : ℝ => ((round x : ℤ) : ℝ)) = (fun x : ℝ => ((⌊x + 1/2⌋ : ℤ) : ℝ)) := by
      funext x; rw [round_eq]
    rw [e]
    exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (measurable_id.add_const _).floor
  exact continuous_abs.measurable.comp (measurable_id.sub h1)

lemma meas_lt (c a : ℝ) : Measurable (fun r : ℝ => c < dZ (a * r)) :=
  measurable_const.lt (measurable_dZ.comp (measurable_const.mul measurable_id))

lemma meas_le (c a : ℝ) : Measurable (fun r : ℝ => c ≤ dZ (a * r)) :=
  measurable_const.le' (measurable_dZ.comp (measurable_const.mul measurable_id))

lemma meas_test1 (X : Data) (k : Kern) (G : Finset (Site X)) :
    Measurable (fun r : ℝ => Test1r X k G r) := by
  unfold Test1r
  refine Measurable.forall (fun Dd => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  refine Measurable.forall (fun ℓ => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  exact meas_lt _ _

lemma meas_test2 (X : Data) (G : Finset (Site X)) :
    Measurable (fun r : ℝ => Test2r X G r) := by
  unfold Test2r
  refine Measurable.forall (fun I => ?_)
  refine Measurable.forall (fun hI => ?_)
  refine Measurable.exists (fun E => ?_)
  refine Measurable.and measurable_const ?_
  refine Measurable.and measurable_const ?_
  refine Measurable.forall (fun x => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  refine Measurable.forall (fun Dd => ?_)
  refine Measurable.forall (fun Dd' => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  refine Measurable.forall (fun y => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.forall (fun y' => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  exact meas_le _ _

/-! ### The frozen statement -/

theorem badRegularity : RootEdge487.BadRegularity := by
  intro X k G
  refine ⟨?_, fun r n => ?_⟩
  · have h : Measurable (fun r => bad X k G r) := ((meas_test1 X k G).and (meas_test2 X G)).not
    exact measurableSet_setOfPred.mpr h
  · unfold bad
    rw [test1r_shift, test2r_shift]


end BadRegProof514
