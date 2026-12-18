import EngineBParts

open scoped BigOperators ENNReal
open MeasureTheory Set Dirty

namespace EngineBMarkov413

attribute [local instance] Classical.propDecidable

theorem measurable_dZ : Measurable dZ := by
  change Measurable (fun x : ℝ => |x - (round x : ℝ)|)
  simp_rw [round_eq]
  fun_prop

theorem weighted_markov {α : Type*} (T : Finset α) (w : α → ℝ)
    (hw : ∀ x ∈ T, 0 ≤ w x) (hmass : ∑ x ∈ T, w x ≤ 1)
    (s : α → Set ℝ) (hs : ∀ x ∈ T, MeasurableSet (s x))
    (B τ : ℝ) (hτ : 0 < τ)
    (hb : ∀ x ∈ T, volume (s x) ≤ ENNReal.ofReal B) :
    volume {r : ℝ | τ < ∑ x ∈ T.filter (fun x => r ∈ s x), w x} ≤
      ENNReal.ofReal (B / τ) := by
  classical
  let f : ℝ → ℝ≥0∞ := fun r => ∑ x ∈ T, (s x).indicator (fun _ => ENNReal.ofReal (w x)) r
  have hf : Measurable f := by
    exact Finset.measurable_sum T fun x hx => measurable_const.indicator (hs x hx)
  have he (r : ℝ) :
      ENNReal.ofReal (∑ x ∈ T.filter (fun x => r ∈ s x), w x) = f r := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x hx => hw x (Finset.mem_filter.mp hx).1)]
    simp only [f, Finset.sum_filter, Set.indicator_apply]
  have hsub : {r : ℝ | τ < ∑ x ∈ T.filter (fun x => r ∈ s x), w x} ⊆
      {r : ℝ | ENNReal.ofReal τ ≤ f r} := by
    intro r hr
    change ENNReal.ofReal τ ≤ f r
    rw [← he r]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hr)
  have hint : (∫⁻ r, f r) ≤ ENNReal.ofReal B := by
    rw [show (∫⁻ r, f r) = ∑ x ∈ T,
      ∫⁻ r, (s x).indicator (fun _ => ENNReal.ofReal (w x)) r from
        lintegral_finsetSum T (fun x hx => measurable_const.indicator (hs x hx))]
    rw [show (∑ x ∈ T, ∫⁻ r, (s x).indicator (fun _ => ENNReal.ofReal (w x)) r) =
      ∑ x ∈ T, ENNReal.ofReal (w x) * volume (s x) from
      Finset.sum_congr rfl (fun x hx => lintegral_indicator_const (hs x hx) _)]
    calc
      (∑ x ∈ T, ENNReal.ofReal (w x) * volume (s x)) ≤
          ∑ x ∈ T, ENNReal.ofReal (w x) * ENNReal.ofReal B :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_right (hb x hx) _)
      _ = ENNReal.ofReal (∑ x ∈ T, w x) * ENNReal.ofReal B := by
        rw [ENNReal.ofReal_sum_of_nonneg hw, Finset.sum_mul]
      _ ≤ 1 * ENNReal.ofReal B :=
        mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hmass) _
      _ = ENNReal.ofReal B := one_mul _
  calc
    volume {r : ℝ | τ < ∑ x ∈ T.filter (fun x => r ∈ s x), w x} ≤
        volume {r : ℝ | ENNReal.ofReal τ ≤ f r} := measure_mono hsub
    _ ≤ (∫⁻ r, f r) / ENNReal.ofReal τ :=
      meas_ge_le_lintegral_div hf.aemeasurable (by simpa using hτ) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal τ := ENNReal.div_le_div_right hint _
    _ = ENNReal.ofReal (B / τ) := (ENNReal.ofReal_div_of_pos hτ).symm

noncomputable def pairEvent (n : ℤ) (δ : ℝ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ}

theorem pairEvent_measurable (n : ℤ) (δ : ℝ) : MeasurableSet (pairEvent n δ) := by
  exact measurableSet_Ici.inter (measurableSet_Iio.inter
    (measurableSet_le (measurable_dZ.comp (measurable_const.mul measurable_id)) measurable_const))

noncomputable def tupleEvent (S : Finset ℕ) (t : ℕ) (δ : ℝ) : Set ℝ :=
  ⋃ a ∈ S, ⋃ b ∈ S, if a = b then ∅ else pairEvent (((a : ℤ) - b) * t) δ

theorem tupleEvent_measurable (S : Finset ℕ) (t : ℕ) (δ : ℝ) :
    MeasurableSet (tupleEvent S t δ) := by
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iUnion
  intro b
  apply MeasurableSet.iUnion
  intro _
  split_ifs
  · exact MeasurableSet.empty
  · exact pairEvent_measurable _ _

theorem tupleEvent_bound (hfreq : EngineBParts.OneFrequency)
    (S : Finset ℕ) (t : ℕ) (ht : 0 < t) (δ : ℝ) :
    volume (tupleEvent S t δ) ≤ ENNReal.ofReal ((S.card : ℝ) ^ 2 * (2 * δ)) := by
  classical
  have hb (a b : ℕ) :
      volume (if a = b then ∅ else pairEvent (((a : ℤ) - b) * t) δ) ≤
        ENNReal.ofReal (2 * δ) := by
    split_ifs with h
    · simp
    · have hn : ((a : ℤ) - b) * t ≠ 0 := by
        apply mul_ne_zero
        · exact sub_ne_zero.mpr (by exact_mod_cast h)
        · exact_mod_cast ht.ne'
      exact (hfreq _ hn δ).1.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  calc
    volume (tupleEvent S t δ) ≤ ∑ a ∈ S,
        volume (⋃ b ∈ S, if a = b then ∅ else pairEvent (((a : ℤ) - b) * t) δ) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ S, ∑ b ∈ S,
        volume (if a = b then ∅ else pairEvent (((a : ℤ) - b) * t) δ) :=
      Finset.sum_le_sum (fun a _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ENNReal.ofReal (2 * δ) :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hb a b))
    _ = ENNReal.ofReal ((S.card : ℝ) ^ 2 * (2 * δ)) := by
      simp [Finset.sum_const, nsmul_eq_mul, pow_two, ENNReal.ofReal_mul, mul_assoc]

end EngineBMarkov413
