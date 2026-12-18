import EngineDefs

/-!
Review check of n32: a Lean proof, against the frozen `EngineDefs` (n12) and `DirtyDefs` (n11),
that `Engine.cmpNu L A0 Y ν n` is real for all real `L A0 Y` and integers `ν n`, following the argument of
the n32 report: `dZ` is even and 1-periodic (via `round_le`, `round_add_intCast`), the existential body `B`
of `Dirty.M1` is even and 1-periodic on the whole line, `Int.fract x ∈ M1 ↔ B x`, hence `M1nu` is invariant
under `θ ↦ 1 - θ` off `{0, 1}`, and `θ ↦ 1 - θ` preserves Lebesgue measure.
-/

open MeasureTheory

namespace CmpRealReview

lemma dZ_neg (x : ℝ) : Dirty.dZ (-x) = Dirty.dZ x := by
  unfold Dirty.dZ
  apply le_antisymm
  · calc |-x - (round (-x) : ℝ)| ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le (-x) (-round x)
      _ = |x - (round x : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring
  · calc |x - (round x : ℝ)| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le x (-round (-x))
      _ = |-x - (round (-x) : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring

lemma dZ_add_int (x : ℝ) (m : ℤ) : Dirty.dZ (x + m) = Dirty.dZ x := by
  unfold Dirty.dZ
  rw [round_add_intCast]
  congr 1; push_cast; ring

/-- The existential body of `Dirty.M1`, on the whole real line. -/
def B (L A0 Y : ℝ) (x : ℝ) : Prop :=
  ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    Dirty.dZ (x - h / kk) ≤ 2 * L ^ A0 / Y

lemma B_add_int (L A0 Y x : ℝ) (m : ℤ) : B L A0 Y (x + m) ↔ B L A0 Y x := by
  unfold B
  constructor
  · rintro ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, h, h1, h2, h3, ?_⟩
    have e : x + (m : ℝ) - (h : ℝ) / (kk : ℝ) = (x - (h : ℝ) / (kk : ℝ)) + (m : ℝ) := by ring
    rw [e, dZ_add_int] at h4
    exact h4
  · rintro ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, h, h1, h2, h3, ?_⟩
    have e : x + (m : ℝ) - (h : ℝ) / (kk : ℝ) = (x - (h : ℝ) / (kk : ℝ)) + (m : ℝ) := by ring
    rw [e, dZ_add_int]
    exact h4

lemma gcd_neg_left' (h : ℤ) (k : ℤ) : Int.gcd (-h) k = Int.gcd h k := by
  simp [Int.gcd, Int.natAbs_neg]

lemma B_neg (L A0 Y x : ℝ) : B L A0 Y (-x) ↔ B L A0 Y x := by
  have key : ∀ y, B L A0 Y y → B L A0 Y (-y) := by
    rintro y ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, -h, h1, h2, ?_, ?_⟩
    · rw [gcd_neg_left']; exact h3
    · have e : -y - ((-h : ℤ) : ℝ) / (kk : ℝ) = -(y - (h : ℝ) / (kk : ℝ)) := by push_cast; ring
      rw [e, dZ_neg]; exact h4
  constructor
  · intro hx
    have := key (-x) hx
    rwa [neg_neg] at this
  · exact key x

lemma fract_mem_M1 (L A0 Y x : ℝ) : Int.fract x ∈ Dirty.M1 L A0 Y ↔ B L A0 Y x := by
  have hx : B L A0 Y (Int.fract x) ↔ B L A0 Y x := by
    rw [← B_add_int L A0 Y (Int.fract x) (⌊x⌋), Int.fract_add_floor]
  show (0 ≤ Int.fract x ∧ Int.fract x < 1 ∧ B L A0 Y (Int.fract x)) ↔ _
  rw [hx]
  exact ⟨fun h => h.2.2, fun h => ⟨Int.fract_nonneg x, Int.fract_lt_one x, h⟩⟩

lemma mem_M1nu_iff (L A0 Y : ℝ) (ν : ℤ) (θ : ℝ) :
    θ ∈ Engine.M1nu L A0 Y ν ↔ (0 ≤ θ ∧ θ < 1) ∧ B L A0 Y (-(ν : ℝ) * θ) := by
  show (0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ Dirty.M1 L A0 Y) ↔ _
  rw [fract_mem_M1]
  exact and_assoc.symm

lemma refl_mem (L A0 Y : ℝ) (ν : ℤ) (θ : ℝ) (h0 : θ ≠ 0) (h1 : θ ≠ 1) :
    (1 - θ) ∈ Engine.M1nu L A0 Y ν ↔ θ ∈ Engine.M1nu L A0 Y ν := by
  rw [mem_M1nu_iff, mem_M1nu_iff]
  have hB : B L A0 Y (-(ν : ℝ) * (1 - θ)) ↔ B L A0 Y (-(ν : ℝ) * θ) := by
    have e : -(ν : ℝ) * (1 - θ) = -(-(ν : ℝ) * θ) + ((-ν : ℤ) : ℝ) := by push_cast; ring
    rw [e, B_add_int, B_neg]
  rw [hB]
  have hI : (0 ≤ 1 - θ ∧ 1 - θ < 1) ↔ (0 ≤ θ ∧ θ < 1) := by
    constructor
    · rintro ⟨a, b⟩
      refine ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le (show θ ≤ 1 by linarith) with h | h
      · exact h
      · exact absurd h h1
    · rintro ⟨a, b⟩
      refine ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le a with h | h
      · linarith
      · exact absurd h.symm h0
  rw [hI]

lemma ae_refl (L A0 Y : ℝ) (ν : ℤ) :
    ((fun t : ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν) =ᵐ[volume] Engine.M1nu L A0 Y ν := by
  have h01 : (volume : Measure ℝ) ({0, 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have hae : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ 0 ∧ θ ≠ 1 := by
    rw [ae_iff]
    apply measure_mono_null _ h01
    intro θ hθ
    simp only [Set.mem_ofPred_eq, ne_eq, not_and_or, not_not] at hθ
    rcases hθ with h | h <;> simp [h]
  filter_upwards [hae] with θ hθ
  exact propext (refl_mem L A0 Y ν θ hθ.1 hθ.2)

lemma conj_char (θ : ℝ) (n : ℤ) :
    (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((1 - θ : ℝ) : ℂ) * (n : ℂ)) := by
  rw [← Complex.exp_conj]
  have h1 : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) =
      -(2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
    ring
  have h2 : 2 * Real.pi * Complex.I * ((1 - θ : ℝ) : ℂ) * (n : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) + -(2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem cmpNu_real (L A0 Y : ℝ) (ν n : ℤ) :
    (starRingEnd ℂ) (Engine.cmpNu L A0 Y ν n) = Engine.cmpNu L A0 Y ν n := by
  unfold Engine.cmpNu
  have hR : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  have hE : MeasurableEmbedding (fun t : ℝ => 1 - t) :=
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
  let f : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))
  have step1 : (starRingEnd ℂ) (∫ θ in Engine.M1nu L A0 Y ν, f θ) =
      ∫ θ in Engine.M1nu L A0 Y ν, (starRingEnd ℂ) (f θ) := integral_conj.symm
  have step2 : (∫ θ in Engine.M1nu L A0 Y ν, (starRingEnd ℂ) (f θ)) =
      ∫ θ in Engine.M1nu L A0 Y ν, f (1 - θ) := by
    congr 1
    ext θ
    exact conj_char θ n
  have step3 : (∫ θ in Engine.M1nu L A0 Y ν, f (1 - θ)) =
      ∫ θ in (fun t : ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν, f (1 - θ) :=
    (setIntegral_congr_set (ae_refl L A0 Y ν)).symm
  have step4 : (∫ θ in (fun t : ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν, f (1 - θ)) =
      ∫ θ in Engine.M1nu L A0 Y ν, f θ :=
    hR.setIntegral_preimage_emb hE f (Engine.M1nu L A0 Y ν)
  exact step1.trans (step2.trans (step3.trans step4))

/-- Exact (not only a.e.) symmetry in `ν`: `M_{-ν} = M_ν` for all real `L A0 Y` (generalizes pin (3)). -/
lemma M1nu_neg (L A0 Y : ℝ) (ν : ℤ) : Engine.M1nu L A0 Y (-ν) = Engine.M1nu L A0 Y ν := by
  ext θ
  rw [mem_M1nu_iff, mem_M1nu_iff]
  have e : -(((-ν : ℤ)) : ℝ) * θ = -(-(ν : ℝ) * θ) := by push_cast; ring
  rw [e, B_neg]

theorem cmpNu_neg_nu (L A0 Y : ℝ) (ν n : ℤ) :
    Engine.cmpNu L A0 Y (-ν) n = Engine.cmpNu L A0 Y ν n := by
  unfold Engine.cmpNu
  rw [M1nu_neg]

/-- Evenness in the frequency, from reality: `cmpNu (-n) = conj (cmpNu n) = cmpNu n`. -/
theorem cmpNu_neg_n (L A0 Y : ℝ) (ν n : ℤ) :
    Engine.cmpNu L A0 Y ν (-n) = Engine.cmpNu L A0 Y ν n := by
  have h := cmpNu_real L A0 Y ν n
  rw [← h]
  unfold Engine.cmpNu
  rw [← integral_conj]
  congr 1
  ext θ
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  ring

end CmpRealReview
