import Mathlib

/-!
unit. The weighted shell lemmas for the tail of (eq:arcint), the paper line 1066 (n41's W1, W2;
n53's L12-L17 by unit shells instead of dyadic ones). Pure analysis: no stage definitions.
`w1`: if `f ≥ 0` is continuous and every interval of length `a` carries mass at most `c`, then
`∫⁻ f(t) (1 + |t|/a)^(-r) ≤ 2 c S(r)`, `S(r) = ∑ (n+1)^(-r)`, for `r > 1`.
`w2`: the same in `t` uniformly in `s`, times `(1 + |s|/D)^(-r)`, on `ℝ × ℝ`, with integrability.
-/

namespace ArcIntTail802

open MeasureTheory

/-- The constant of the unit shells. -/
noncomputable def shellS (r : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-r)

theorem summable_shell (r : ℝ) (hr : 1 < r) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-r)) := by
  have h := (Real.summable_nat_rpow_inv (p := r)).2 hr
  have h2 := (summable_nat_add_iff 1).2 h
  refine h2.congr (fun n => ?_)
  push_cast
  rw [Real.rpow_neg (by positivity)]

theorem shellS_nonneg (r : ℝ) : 0 ≤ shellS r :=
  tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)

/-- The unit shells `n a ≤ |t| < (n+1) a`. -/
def shell (a : ℝ) (n : ℕ) : Set ℝ := {t : ℝ | (n : ℝ) * a ≤ |t| ∧ |t| < ((n : ℝ) + 1) * a}

theorem shell_meas (a : ℝ) (n : ℕ) : MeasurableSet (shell a n) := by
  have h1 : MeasurableSet {t : ℝ | (n : ℝ) * a ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have h2 : MeasurableSet {t : ℝ | |t| < ((n : ℝ) + 1) * a} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  exact h1.inter h2

theorem shell_disj (a : ℝ) (ha : 0 < a) : Pairwise (Function.onFun Disjoint (shell a)) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro t ht1 ht2
  obtain ⟨h1, h2⟩ := ht1
  obtain ⟨h3, h4⟩ := ht2
  apply hnm
  have e1 : (n : ℝ) < (m : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h4) ha.le
  have e2 : (m : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h3 h2) ha.le
  have f1 : n < m + 1 := by exact_mod_cast e1
  have f2 : m < n + 1 := by exact_mod_cast e2
  omega

theorem shell_cover (a : ℝ) (ha : 0 < a) : (⋃ n : ℕ, shell a n) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨⌊|t| / a⌋₊, ?_⟩
  show (⌊|t| / a⌋₊ : ℝ) * a ≤ |t| ∧ |t| < ((⌊|t| / a⌋₊ : ℝ) + 1) * a
  constructor
  · have h := Nat.floor_le (div_nonneg (abs_nonneg t) ha.le)
    calc (⌊|t| / a⌋₊ : ℝ) * a ≤ |t| / a * a := mul_le_mul_of_nonneg_right h ha.le
      _ = |t| := div_mul_cancel₀ _ ha.ne'
  · have h := Nat.lt_floor_add_one (|t| / a)
    calc |t| = |t| / a * a := (div_mul_cancel₀ _ ha.ne').symm
      _ < ((⌊|t| / a⌋₊ : ℝ) + 1) * a := mul_lt_mul_of_pos_right h ha

theorem shell_sub (a : ℝ) (n : ℕ) :
    shell a n ⊆ Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a) ∪
      Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a) := by
  intro t ht
  obtain ⟨h1, h2⟩ := ht
  have e : ((n : ℝ) + 1) * a = (n : ℝ) * a + a := by ring
  rw [e] at h2
  rcases le_or_gt 0 t with h | h
  · left
    rw [abs_of_nonneg h] at h1 h2
    exact ⟨h1, h2.le⟩
  · right
    rw [abs_of_neg h] at h1 h2
    constructor <;> linarith

/-- W1, unit shells, in `ℝ≥0∞`. -/
theorem w1 (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) (a c r : ℝ) (ha : 0 < a)
    (hr : 1 < r) (hI : ∀ u : ℝ, (∫ t in u..(u + a), f t) ≤ c) :
    (∫⁻ t, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r))) ≤ ENNReal.ofReal (2 * c * shellS r) := by
  have hc : 0 ≤ c :=
    le_trans (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf0 t)) (hI 0)
  have hS := shellS_nonneg r
  have hIcc : ∀ u : ℝ, (∫⁻ t in Set.Icc u (u + a), ENNReal.ofReal (f t)) ≤ ENNReal.ofReal c := by
    intro u
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc (ae_of_all _ (fun t => hf0 t))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact hI u
  have hshell : ∀ n : ℕ, (∫⁻ t in shell a n, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal (2 * c) := by
    intro n
    calc (∫⁻ t in shell a n, ENNReal.ofReal (f t))
        ≤ ∫⁻ t in Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a) ∪
            Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a), ENNReal.ofReal (f t) :=
          lintegral_mono_set (shell_sub a n)
      _ ≤ (∫⁻ t in Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a), ENNReal.ofReal (f t)) +
            ∫⁻ t in Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a), ENNReal.ofReal (f t) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal c := add_le_add (hIcc _) (hIcc _)
      _ = ENNReal.ofReal (2 * c) := by
          rw [← ENNReal.ofReal_add hc hc]
          ring_nf
  have hw : ∀ n : ℕ, ∀ t ∈ shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (f t) := by
    intro n t ht
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (n : ℝ) + 1 ≤ 1 + |t| / a := by
      have : (n : ℝ) ≤ |t| / a := (le_div_iff₀ ha).2 ht.1
      linarith
    have h2 : (1 + |t| / a) ^ (-r) ≤ ((n : ℝ) + 1) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    calc f t * (1 + |t| / a) ^ (-r) ≤ f t * ((n : ℝ) + 1) ^ (-r) :=
          mul_le_mul_of_nonneg_left h2 (hf0 t)
      _ = ((n : ℝ) + 1) ^ (-r) * f t := mul_comm _ _
  calc (∫⁻ t, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)))
      = ∫⁻ t in ⋃ n : ℕ, shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) := by
        rw [shell_cover a ha, Measure.restrict_univ]
    _ = ∑' n : ℕ, ∫⁻ t in shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) :=
        lintegral_iUnion (shell_meas a) (shell_disj a ha) _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (2 * c) := by
        apply ENNReal.tsum_le_tsum
        intro n
        calc (∫⁻ t in shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)))
            ≤ ∫⁻ t in shell a n, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (f t) :=
              setLIntegral_mono' (shell_meas a n) (hw n)
          _ = ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ∫⁻ t in shell a n, ENNReal.ofReal (f t) :=
              lintegral_const_mul _ hf.measurable.ennreal_ofReal
          _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (2 * c) := by
              gcongr
              exact hshell n
    _ = (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r))) * ENNReal.ofReal (2 * c) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (shellS r) * ENNReal.ofReal (2 * c) := by
        rw [shellS, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_shell r hr)]
    _ = ENNReal.ofReal (2 * c * shellS r) := by
        rw [← ENNReal.ofReal_mul hS]
        ring_nf

/-- The weight `(1 + |u|/e)^(-r)` lies in `[0, 1]` and is continuous. -/
theorem wt_le_one (u e r : ℝ) (he : 0 < e) (hr : 0 ≤ r) :
    0 ≤ (1 + |u| / e) ^ (-r) ∧ (1 + |u| / e) ^ (-r) ≤ 1 := by
  have h1 : 1 ≤ 1 + |u| / e := by
    have := div_nonneg (abs_nonneg u) he.le
    linarith
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)⟩

theorem cont_wt (e r : ℝ) (he : 0 < e) : Continuous (fun u : ℝ => (1 + |u| / e) ^ (-r)) := by
  apply Continuous.rpow_const
  · exact continuous_const.add (continuous_abs.div_const e)
  · intro u
    left
    have := div_nonneg (abs_nonneg u) he.le
    linarith

/-- W2 on `ℝ × ℝ`: integrability and the bound, uniformly in the shift. -/
theorem w2 (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (hf0 : ∀ s t, 0 ≤ f s t)
    (a D c r : ℝ) (ha : 0 < a) (hD : 0 < D) (hr : 1 < r)
    (hI : ∀ s u : ℝ, (∫ t in u..(u + a), f s t) ≤ c) :
    Integrable (fun p : ℝ × ℝ => f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) ∧
    (∫ p : ℝ × ℝ, f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) ≤
      2 * c * shellS r * (2 * D * shellS r) := by
  have hc : 0 ≤ c :=
    le_trans (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf0 0 t)) (hI 0 0)
  have hS := shellS_nonneg r
  have hfs : ∀ s, Continuous (f s) := fun s => hf.comp (continuous_const.prodMk continuous_id)
  have hGc : Continuous (fun p : ℝ × ℝ =>
      f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
    (hf.mul ((cont_wt a r ha).comp continuous_snd)).mul ((cont_wt D r hD).comp continuous_fst)
  have hG0 : ∀ p : ℝ × ℝ, 0 ≤ f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r) := by
    intro p
    have := hf0 p.1 p.2
    positivity
  have hlin : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      (f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r))) ≤
      ENNReal.ofReal (2 * c * shellS r * (2 * D * shellS r)) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hGc.measurable.ennreal_ofReal.aemeasurable]
    have hsw : ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) ≤ ENNReal.ofReal (2 * D * shellS r) := by
      have h := w1 (fun _ => (1 : ℝ)) continuous_const (fun _ => zero_le_one) D D r hD hr
        (fun u => by rw [intervalIntegral.integral_const]; simp)
      simpa using h
    calc (∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
          (f (s, t).1 (s, t).2 * (1 + |(s, t).2| / a) ^ (-r) * (1 + |(s, t).1| / D) ^ (-r)))
        = ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) *
            ∫⁻ t : ℝ, ENNReal.ofReal (f s t * (1 + |t| / a) ^ (-r)) := by
          congr 1
          funext s
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          funext t
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only
          ring
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) * ENNReal.ofReal (2 * c * shellS r) := by
          apply lintegral_mono
          intro s
          dsimp only
          gcongr
          exact w1 (f s) (hfs s) (fun t => hf0 s t) a c r ha hr (hI s)
      _ = (∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r))) * ENNReal.ofReal (2 * c * shellS r) :=
          lintegral_mul_const _ (cont_wt D r hD).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (2 * D * shellS r) * ENNReal.ofReal (2 * c * shellS r) := by
          gcongr
      _ = ENNReal.ofReal (2 * c * shellS r * (2 * D * shellS r)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  constructor
  · exact ⟨hGc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG0)).2
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hGc.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

end ArcIntTail802
