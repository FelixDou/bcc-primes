import Mathlib

open MeasureTheory Set
open scoped FourierTransform ContDiff

noncomputable section
namespace CompactWitness

def bump (s : ℝ) : ℝ := expNegInvGlue (1 - s ^ 2)

lemma bump_nonneg (s : ℝ) : 0 ≤ bump s := expNegInvGlue.nonneg _

lemma bump_le_one (s : ℝ) : bump s ≤ 1 := by
  unfold bump expNegInvGlue
  split_ifs with h
  · norm_num
  · apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge h))

lemma bump_zero (s : ℝ) (hs : 1 ≤ |s|) : bump s = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have h := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg s) |>.2 hs
  nlinarith [sq_abs s]

lemma bump_at_zero : bump 0 = Real.exp (-1) := by
  norm_num [bump, expNegInvGlue]

lemma bump_smooth : ContDiff ℝ ∞ bump := by
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma bump_compact : HasCompactSupport bump := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro s hs
  apply bump_zero
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · exact (by linarith : 1 ≤ -s).trans (neg_le_abs s)
  · exact hs.le.trans (le_abs_self s)

def bumpSchwartz : SchwartzMap ℝ ℂ :=
  (bump_compact.comp_left (g := fun x : ℝ ↦ (x : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump_smooth)

@[simp] lemma bumpSchwartz_apply (s : ℝ) : bumpSchwartz s = (bump s : ℂ) := rfl

def spectrum : SchwartzMap ℝ ℂ := 𝓕 bumpSchwartz

def mass : ℝ := ∫ v : ℝ, ‖spectrum v‖
def moment : ℝ := ∫ v : ℝ, |v| * ‖spectrum v‖
def denom : ℝ := 1 + mass + moment
def psi (s : ℝ) : ℝ := denom⁻¹ * bump s
def g (v : ℝ) : ℂ := (denom⁻¹ : ℝ) • spectrum v

lemma mass_nonneg : 0 ≤ mass := integral_nonneg (fun _ ↦ norm_nonneg _)
lemma moment_nonneg : 0 ≤ moment :=
  integral_nonneg (fun v ↦ mul_nonneg (abs_nonneg v) (norm_nonneg _))
lemma one_le_denom : 1 ≤ denom := by
  unfold denom
  linarith [mass_nonneg, moment_nonneg]
lemma denom_pos : 0 < denom := lt_of_lt_of_le zero_lt_one one_le_denom

lemma moment_integrable : Integrable (fun v : ℝ ↦ |v| * ‖spectrum v‖) := by
  simpa only [pow_one, Real.norm_eq_abs] using spectrum.integrable_pow_mul volume 1

lemma g_integrable : Integrable g := by
  change Integrable (fun v : ℝ ↦ (denom⁻¹ : ℝ) • spectrum v)
  exact Integrable.smul (denom⁻¹ : ℝ) (spectrum.integrable (μ := volume))

lemma norm_g (v : ℝ) : ‖g v‖ = denom⁻¹ * ‖spectrum v‖ := by
  simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr denom_pos)]

lemma psi_nonneg (s : ℝ) : 0 ≤ psi s :=
  mul_nonneg (inv_nonneg.mpr denom_pos.le) (bump_nonneg s)

lemma psi_bound (s : ℝ) : |psi s| ≤ 1 := by
  rw [abs_of_nonneg (psi_nonneg s)]
  calc
    psi s ≤ denom⁻¹ * 1 := mul_le_mul_of_nonneg_left (bump_le_one s)
      (inv_nonneg.mpr denom_pos.le)
    _ ≤ 1 := by simpa using (inv_le_one₀ denom_pos).mpr one_le_denom

lemma psi_support (s : ℝ) (hs : 1 ≤ |s|) : psi s = 0 := by
  simp [psi, bump_zero s hs]

lemma psi_compact : HasCompactSupport psi := by
  exact bump_compact.comp_left (show denom⁻¹ * (0 : ℝ) = 0 from mul_zero _)

lemma psi_at_zero : psi 0 = denom⁻¹ * Real.exp (-1) := by
  rw [psi, bump_at_zero]

lemma psi_zero_pos : 0 < psi 0 := by
  rw [psi_at_zero]
  exact mul_pos (inv_pos.mpr denom_pos) (Real.exp_pos _)

lemma g_mass : (∫ v : ℝ, ‖g v‖) ≤ 1 := by
  simp_rw [norm_g]
  rw [integral_const_mul]
  change denom⁻¹ * mass ≤ 1
  rw [← div_eq_inv_mul, div_le_one denom_pos]
  unfold denom
  linarith [moment_nonneg]

lemma spectrum_tail (V : ℝ) (hV : 0 < V) :
    (∫ v in {v : ℝ | V < |v|}, ‖spectrum v‖) ≤ moment / V := by
  apply (le_div_iff₀ hV).mpr
  rw [mul_comm, ← integral_const_mul]
  calc
    (∫ v in {v : ℝ | V < |v|}, V * ‖spectrum v‖) ≤
        ∫ v in {v : ℝ | V < |v|}, |v| * ‖spectrum v‖ := by
      apply setIntegral_mono_on
        ((spectrum.integrable (μ := volume)).norm.const_mul V).integrableOn
        moment_integrable.integrableOn
        (measurableSet_lt measurable_const measurable_id.abs)
      intro v hv
      exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)
    _ ≤ moment := setIntegral_le_integral moment_integrable
      (Filter.Eventually.of_forall (fun v ↦ mul_nonneg (abs_nonneg v) (norm_nonneg _)))

lemma g_tail (V : ℝ) (hV : 0 < V) :
    (∫ v in {v : ℝ | V < |v|}, ‖g v‖) ≤ 1 / V := by
  simp_rw [norm_g]
  rw [integral_const_mul]
  calc
    denom⁻¹ * (∫ v in {v : ℝ | V < |v|}, ‖spectrum v‖) ≤
        denom⁻¹ * (moment / V) :=
      mul_le_mul_of_nonneg_left (spectrum_tail V hV) (inv_nonneg.mpr denom_pos.le)
    _ = (moment / denom) / V := by ring
    _ ≤ 1 / V := by
      apply div_le_div_of_nonneg_right _ hV.le
      apply (div_le_one denom_pos).mpr
      unfold denom
      linarith [mass_nonneg]

lemma spectrum_inversion (s : ℝ) :
    (bump s : ℂ) = ∫ v : ℝ, spectrum v *
      Complex.exp (2 * Real.pi * Complex.I * ((v * s : ℝ) : ℂ)) := by
  have hi := congrArg (fun f : SchwartzMap ℝ ℂ ↦ f s)
    (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) bumpSchwartz)
  change (𝓕⁻ spectrum) s = (bump s : ℂ) at hi
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  rw [← hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm (spectrum v)]
  congr 2
  push_cast
  ring

lemma representation (s : ℝ) :
    ((psi s : ℝ) : ℂ) = ∫ v : ℝ, g v *
      Complex.exp (2 * Real.pi * Complex.I * ((v * s : ℝ) : ℂ)) := by
  calc
    ((psi s : ℝ) : ℂ) = (denom⁻¹ : ℝ) • (bump s : ℂ) := by
      simp [psi, Complex.real_smul]
    _ = (denom⁻¹ : ℝ) • (∫ v : ℝ, spectrum v *
        Complex.exp (2 * Real.pi * Complex.I * ((v * s : ℝ) : ℂ))) := by
      rw [spectrum_inversion]
    _ = ∫ v : ℝ, g v *
        Complex.exp (2 * Real.pi * Complex.I * ((v * s : ℝ) : ℂ)) := by
      rw [← integral_smul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v ↦ (smul_mul_assoc
        (denom⁻¹ : ℝ) (spectrum v)
        (Complex.exp (2 * Real.pi * Complex.I * ((v * s : ℝ) : ℂ)))).symm)

-- These four clauses have exactly the event-16 PsiRep shapes.
def PsiRep (p : ℝ → ℝ) (f : ℝ → ℂ) (G0 G1 : ℝ) : Prop :=
  Integrable f ∧
  (∀ s : ℝ, ((p s : ℝ) : ℂ) = ∫ v : ℝ, f v *
    Complex.exp (2 * Real.pi * Complex.I * ((v * s : ℝ) : ℂ))) ∧
  (∫ v : ℝ, ‖f v‖) ≤ G0 ∧
  (∀ V : ℝ, 0 < V → (∫ v in {v : ℝ | V < |v|}, ‖f v‖) ≤ G1 / V)

theorem witness : PsiRep psi g 1 1 ∧ HasCompactSupport psi ∧
    (∀ s : ℝ, 1 ≤ |s| → psi s = 0) ∧
    (∀ s : ℝ, |psi s| ≤ 1) ∧ 0 < psi 0 :=
  ⟨⟨g_integrable, representation, g_mass, g_tail⟩, psi_compact,
    psi_support, psi_bound, psi_zero_pos⟩

lemma mass_identity : (∫ v : ℝ, ‖g v‖) = mass / denom := by
  simp_rw [norm_g]
  rw [integral_const_mul]
  exact (div_eq_inv_mul mass denom).symm

lemma mass_lt_one : (∫ v : ℝ, ‖g v‖) < 1 := by
  rw [mass_identity, div_lt_one denom_pos]
  unfold denom
  linarith [moment_nonneg]

lemma mass_pos : 0 < ∫ v : ℝ, ‖g v‖ := by
  have hi : (psi 0 : ℂ) = ∫ v : ℝ, g v := by simpa using representation 0
  have hn : ‖(psi 0 : ℂ)‖ ≤ ∫ v : ℝ, ‖g v‖ := by
    rw [hi]
    exact norm_integral_le_integral_norm _
  have hp : ‖(psi 0 : ℂ)‖ = psi 0 := by
    simp [abs_of_pos psi_zero_pos]
  rw [hp] at hn
  exact psi_zero_pos.trans_le hn

lemma zero_mass_control : ¬ PsiRep psi g 0 1 := by
  intro h
  have hc := h.2.2.1
  linarith [mass_pos]

lemma endpoint_pins : psi (-1) = 0 ∧ psi 1 = 0 ∧ psi 2 = 0 ∧
    bump 0 = Real.exp (-1) ∧ bump (1/2) = Real.exp (-4/3) := by
  refine ⟨psi_support _ (by norm_num), psi_support _ (by norm_num),
    psi_support _ (by norm_num), bump_at_zero, ?_⟩
  norm_num [bump, expNegInvGlue]

lemma endpoint_control : ¬ 0 < psi 1 := by
  rw [endpoint_pins.2.1]
  exact lt_irrefl 0

lemma psi_pos_iff (s : ℝ) : 0 < psi s ↔ |s| < 1 := by
  constructor
  · intro hp
    by_contra hs
    rw [psi_support s (le_of_not_gt hs)] at hp
    exact (lt_irrefl 0) hp
  · intro hs
    apply mul_pos (inv_pos.mpr denom_pos)
    apply expNegInvGlue.pos_of_pos
    have hsq := (sq_lt_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 1)).2 hs
    nlinarith [sq_abs s]

end CompactWitness
