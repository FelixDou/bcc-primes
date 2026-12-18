import EngineDefs

/-! Local proof of `Engine.DefsPins` (not for the gate until the audit passes). -/

namespace EnginePinsProof

open Reg Count Dirty Matrix Engine

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem dZ_neg (x : ℝ) : dZ (-x) = dZ x := by
  unfold dZ
  apply le_antisymm
  · calc |-x - round (-x)| ≤ |-x - ((-(round x) : ℤ) : ℝ)| := round_le (-x) (-(round x))
      _ = |x - round x| := by
        push_cast
        rw [show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg]
  · calc |x - round x| ≤ |x - ((-(round (-x)) : ℤ) : ℝ)| := round_le x (-(round (-x)))
      _ = |-x - round (-x)| := by
        push_cast
        rw [show x - -(round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg]

theorem dZ_add_int (x : ℝ) (n : ℤ) : dZ (x + n) = dZ x := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

theorem key (θ : ℝ) (m : ℤ) (L A0 Y : ℝ) :
    (∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
      dZ ((-θ + m) - h / kk) ≤ 2 * L ^ A0 / Y) ↔
    (∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
      dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y) := by
  have hd : ∀ (h : ℤ) (kk : ℕ), dZ ((-θ + m) - h / kk) = dZ (θ - ((-h : ℤ) : ℝ) / kk) := by
    intro h kk
    rw [show (-θ + m) - (h : ℝ) / kk = -(θ - ((-h : ℤ) : ℝ) / kk) + (m : ℝ) by push_cast; ring]
    rw [dZ_add_int, dZ_neg]
  constructor
  · rintro ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, -h, h1, h2, by rw [Int.neg_gcd]; exact h3, ?_⟩
    rw [← hd]; exact h4
  · rintro ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, -h, h1, h2, by rw [Int.neg_gcd]; exact h3, ?_⟩
    rw [hd, neg_neg]; exact h4

theorem M1nu_neg_one (L A0 Y : ℝ) : M1nu L A0 Y (-1) = M1 L A0 Y := by
  ext θ
  show (0 ≤ θ ∧ θ < 1 ∧ Int.fract (-((-1 : ℤ) : ℝ) * θ) ∈ M1 L A0 Y) ↔ θ ∈ M1 L A0 Y
  have e : -((-1 : ℤ) : ℝ) * θ = θ := by push_cast; ring
  rw [e]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rwa [Int.fract_eq_self.2 ⟨h0, h1⟩] at h2
  · intro h
    have h' := h
    obtain ⟨h0, h1, -⟩ := h'
    exact ⟨h0, h1, by rwa [Int.fract_eq_self.2 ⟨h0, h1⟩]⟩

theorem M1nu_one (L A0 Y : ℝ) : M1nu L A0 Y 1 = M1 L A0 Y := by
  ext θ
  show (0 ≤ θ ∧ θ < 1 ∧ Int.fract (-((1 : ℤ) : ℝ) * θ) ∈ M1 L A0 Y) ↔ θ ∈ M1 L A0 Y
  have e1 : -((1 : ℤ) : ℝ) * θ = -θ := by push_cast; ring
  have hf : Int.fract (-θ) = -θ + ((-⌊-θ⌋ : ℤ) : ℝ) := by
    unfold Int.fract; push_cast; ring
  have hf0 : 0 ≤ -θ + ((-⌊-θ⌋ : ℤ) : ℝ) := hf ▸ Int.fract_nonneg _
  have hf1 : -θ + ((-⌊-θ⌋ : ℤ) : ℝ) < 1 := hf ▸ Int.fract_lt_one _
  rw [e1, hf]
  simp only [M1, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1, -, -, h2⟩
    exact ⟨h0, h1, (key θ (-⌊-θ⌋) L A0 Y).1 h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, hf0, hf1, (key θ (-⌊-θ⌋) L A0 Y).2 h2⟩

theorem measurable_dZ : Measurable dZ := by
  have h : dZ = fun x : ℝ => |x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by
    funext x; unfold dZ; rw [round_eq]
  rw [h]
  have hc : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
  have hf : Measurable (fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ℝ)) :=
    hc.comp (Int.measurable_floor.comp (measurable_id.add_const _))
  exact continuous_abs.measurable.comp (measurable_id.sub hf)

theorem measurableSet_M1 (L A0 Y : ℝ) : MeasurableSet (M1 L A0 Y) := by
  have e : M1 L A0 Y = Set.Ici 0 ∩ Set.Iio 1 ∩ ⋃ kk : ℕ, ⋃ h : ℤ,
      ({θ : ℝ | 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1} ∩
        (fun θ : ℝ => dZ (θ - h / kk)) ⁻¹' Set.Iic (2 * L ^ A0 / Y)) := by
    ext θ
    simp only [M1, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_Iic, and_assoc]
  rw [e]
  refine (measurableSet_Ici.inter measurableSet_Iio).inter
    (MeasurableSet.iUnion fun kk => MeasurableSet.iUnion fun h => ?_)
  exact (MeasurableSet.const _).inter
    ((measurable_dZ.comp (measurable_id.sub_const _)) measurableSet_Iic)

theorem measurableSet_M1nu (L A0 Y : ℝ) (ν : ℤ) : MeasurableSet (M1nu L A0 Y ν) := by
  have e : M1nu L A0 Y ν =
      Set.Ici 0 ∩ Set.Iio 1 ∩ (fun θ : ℝ => Int.fract (-(ν : ℝ) * θ)) ⁻¹' M1 L A0 Y := by
    ext θ
    simp only [M1nu, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio,
      Set.mem_preimage, and_assoc]
  rw [e]
  exact (measurableSet_Ici.inter measurableSet_Iio).inter
    ((measurable_fract.comp (measurable_const.mul measurable_id)) (measurableSet_M1 L A0 Y))

theorem cmpNu_zero (L A0 Y : ℝ) (ν : ℤ) :
    cmpNu L A0 Y ν 0 = ((MeasureTheory.volume (M1nu L A0 Y ν)).toReal : ℂ) := by
  unfold cmpNu
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero]
  rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one]
  rfl

theorem envNu_zero (k : Kern) (ν : ℤ) (z z' : Vec) (a b : ℕ) : envNu k ν z z' 0 a b = 0 := by
  unfold envNu
  split_ifs <;> simp

theorem envNu_ndvd (k : Kern) (ν : ℤ) (a b : ℕ) : envNu k ν (1, 0) (0, 3) 2 a b = 0 := by
  unfold envNu
  rw [if_neg (by unfold Count.det; decide)]

theorem envNu_val : envNu ⟨1, 2, fun _ => 1, id, fun _ => 0⟩ 2 (1, 0) (0, 6) 2 1 1 = -3 / 2 := by
  have hd : Count.det (1, 0) (0, 6) = 6 := by unfold Count.det; decide
  unfold envNu
  simp only [hd]
  norm_num

theorem lineZ_val : lineZ 5 3 2 = some 4 := by
  unfold lineZ
  rw [if_neg (by decide)]
  congr 1
  rw [mul_inv_eq_iff_eq_mul₀ (by decide)]
  decide

theorem ellP_val1 : ellP 5 2 7 3 = some 3 := by
  unfold ellP lineP
  rw [if_neg (by decide)]
  congr 1
  rw [mul_inv_eq_iff_eq_mul₀ (by decide)]
  decide

theorem ellP_val2 : ellP 7 2 7 3 = none := by
  unfold ellP lineP
  rw [if_pos (by decide)]

theorem SL3_card : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  decide

theorem SL3_none :
    (Finset.univ.filter
      (fun g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) => ellSL 3 1 g0 = none)).card = 6 := by
  decide

theorem pins : Engine.DefsPins := by
  refine ⟨fun _ _ => rfl, ?_, lineZ_val, ellP_val1, ellP_val2, fun _ _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, M1nu_neg_one, M1nu_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SL3_card, SL3_none,
    envNu_zero, envNu_ndvd, envNu_val, cmpNu_zero, measurableSet_M1, measurableSet_M1nu⟩
  · intro p x; simp [lineZ]
  · decide
  · decide
  · decide
  · unfold Cnu Primitive; decide
  · unfold Cnu Primitive; decide
  · unfold Cnu Primitive; decide
  · unfold Cnu Primitive; decide

end EnginePinsProof
