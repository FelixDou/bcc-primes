import RootVMeas479

/-! Gate proof of n70 VMeas, taken from proof module VMeasCheck488.lean:
measurability atoms of `Vset` against the frozen definitions. -/

namespace VMeasProof505
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

/-- `dZ` is measurable: `round x = ⌊x + 1/2⌋` (`round_eq`) and `Measurable.floor`. -/
theorem meas_dZ : Measurable dZ := by
  have h : dZ = fun x : ℝ => |x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by
    funext x; simp only [dZ, round_eq]
  rw [h]
  have hf : Measurable (fun x : ℝ => ⌊x + 1 / 2⌋) := (measurable_id.add_const _).floor
  exact (measurable_id.sub ((Measurable.of_discrete).comp hf)).abs

/-- The root slope, with total division and no nonvanishing hypothesis. -/
theorem meas_rho (ν : ℤ) (z : Vec) : Measurable (fun q : ℝ × ℝ × ℝ => rhoR ν q.2.2 z) := by
  unfold rhoR tau
  fun_prop

/-- Both coordinates of `gEr`, with total division by `A * s`. -/
theorem meas_gEr (ν : ℤ) (A B : ℝ) (z : Vec) :
    Measurable (fun q : ℝ × ℝ × ℝ => gEr ν A B q.1 q.2.1 q.2.2 z) := by
  unfold gEr tau
  fun_prop

lemma ms_imp (p : Prop) {s : ℝ × ℝ × ℝ → Prop}
    (h : p → MeasurableSet {a | s a}) : MeasurableSet {a | p → s a} := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simp [hp]

theorem meas_test1 (X : Data) (k : Kern) (G : Finset (Site X)) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : Measurable f) : MeasurableSet {q | Test1r X k G (f q)} := by
  have key : ∀ (c m : ℝ), MeasurableSet {q : ℝ × ℝ × ℝ | c < dZ (m * f q)} := fun c m =>
    measurableSet_lt measurable_const (meas_dZ.comp (measurable_const.mul hf))
  simp only [Test1r, Set.ofPred_forall]
  repeat' first
    | exact key _ _
    | refine MeasurableSet.iInter fun _ => ?_

theorem meas_test2 (X : Data) (G : Finset (Site X)) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : Measurable f) : MeasurableSet {q | Test2r X G (f q)} := by
  have key : ∀ (c m : ℝ), MeasurableSet {q : ℝ × ℝ × ℝ | c ≤ dZ (m * f q)} := fun c m =>
    measurableSet_le measurable_const (meas_dZ.comp (measurable_const.mul hf))
  simp only [Test2r, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  repeat' first
    | exact MeasurableSet.const _
    | exact key _ _
    | refine MeasurableSet.iInter fun _ => ?_
    | refine MeasurableSet.iUnion fun _ => ?_
    | refine MeasurableSet.inter ?_ ?_

/-- The frozen VMeas, as a local kernel check of the report's V1-V5 conclusion. -/
theorem vmeas : VMeas := by
  intro X k ν A B R p
  have hbox : MeasurableSet rootBox := by
    unfold rootBox
    exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)
  have : Vset X k ν A B R p = rootBox ∩ ⋂ j : Fin (2 * R + 1),
      ({q : ℝ × ℝ × ℝ | InW A B (gEr ν A B q.1 q.2.1 q.2.2 (p j).1)} ∩
        ({q | Test1r X k (p j).2 (rhoR ν q.2.2 (p j).1)} ∩
          {q | Test2r X (p j).2 (rhoR ν q.2.2 (p j).1)})) := by
    ext q; simp [Vset, Vcond]
  rw [this]
  refine hbox.inter (MeasurableSet.iInter fun j => ?_)
  refine MeasurableSet.inter ?_ ((meas_test1 _ _ _ (meas_rho _ _)).inter (meas_test2 _ _ (meas_rho _ _)))
  have hg := meas_gEr ν A B (p j).1
  simp only [InW, Set.ofPred_and]
  exact (measurableSet_le measurable_const hg.fst).inter ((measurableSet_le hg.fst measurable_const).inter
    ((measurableSet_le measurable_const hg.snd).inter (measurableSet_le hg.snd measurable_const)))

end VMeasProof505

