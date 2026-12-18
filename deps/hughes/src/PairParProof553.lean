import PairPar

namespace EnginePairPlan

lemma par_log_constant : Real.log (31 * 514) ≤ 10 := by
  have hs := Real.sum_le_exp_of_nonneg (x := (10 : ℝ)) (by norm_num) 13
  norm_num [Finset.sum_range_succ] at hs
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

lemma par_logb_bound {A L : ℝ} (hA : 1 ≤ A) (hL : 2 ≤ L)
    (ha : Real.log A ≤ 2 * L) :
    0 < Real.logb 2 (16 * A) ∧ Real.logb 2 (16 * A) ≤ 5 * L := by
  have hApos : 0 < A := by linarith
  have hl2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2pos : 0 < Real.log 2 := by linarith
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 4
    norm_num at h
    exact h
  have hid : Real.logb 2 (16 * A) = 4 + Real.log A / Real.log 2 := by
    rw [Real.logb, Real.log_mul (by norm_num) hApos.ne', h16]
    field_simp
  have hd : Real.log A / Real.log 2 ≤ 3 * L := by
    apply (div_le_iff₀ hl2pos).mpr
    have hm := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ L by linarith)
    nlinarith
  have hd0 : 0 ≤ Real.log A / Real.log 2 :=
    div_nonneg (Real.log_nonneg hA) hl2pos.le
  rw [hid]
  constructor <;> linarith

theorem par_main : Par := by
  intro K0 κ θ cθ L d0 Y A J R hK hκ hθ hc hL hJ hR hd hdlog hY hYlog hA hAlog
  have hKr : (1 : ℝ) ≤ K0 := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hKpos : (0 : ℝ) < K0 := by linarith
  let δ : ℝ := (θ + κ) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hLam : 0 < θ + 2 * κ := by positivity
  rcases max_le_iff.mp hL with ⟨ha, hb⟩
  rcases max_le_iff.mp ha with ⟨hL2, h20root⟩
  rcases max_le_iff.mp hb with ⟨hc1, hδroot⟩
  rcases max_le_iff.mp hc1 with ⟨hKroot, hcroot⟩
  have hLp : 0 < L := by linarith
  have h20 : (20 : ℝ) ≤ L ^ (θ + 2 * κ) :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) hLp.le hLam).mp
      (by simpa only [one_div] using h20root)
  have h4K : 4 * (K0 : ℝ) ≤ L ^ κ :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hLp.le hκ).mp
      (by simpa only [one_div] using hKroot)
  have h2c : 2 * cθ ≤ L ^ (2 * κ) :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hLp.le (by positivity)).mp
      (by simpa only [one_div] using hcroot)
  have h4δ : 4 * (K0 : ℝ) * (5 : ℝ) ^ δ / δ ≤ L ^ δ :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hLp.le hδ).mp
      (by simpa only [δ, one_div] using hδroot)
  have hκ0 : 0 ≤ L ^ κ := (Real.rpow_pos_of_pos hLp _).le
  have hθ0 : 0 ≤ L ^ θ := (Real.rpow_pos_of_pos hLp _).le
  have hδ0 : 0 ≤ L ^ δ := (Real.rpow_pos_of_pos hLp _).le
  have hκ1 : 1 ≤ L ^ κ := by linarith
  have hJle : (J : ℝ) ≤ L ^ κ := by
    rw [hJ]
    exact Nat.floor_le hκ0
  have hJ1 : (J : ℝ) + 1 ≤ 2 * L ^ κ := by linarith
  have hn : (K0 : ℝ) * ((J : ℝ) + 1) ≤ 2 * K0 * L ^ κ := by
    nlinarith [mul_le_mul_of_nonneg_left hJ1 hK0]
  have hRle : L ^ (θ + 2 * κ) ≤ (R : ℝ) := by
    rw [hR]
    exact Nat.le_ceil _
  have hp1 : L ^ (κ + θ) * L ^ κ = L ^ (θ + 2 * κ) := by
    rw [← Real.rpow_add hLp]
    congr 1
    ring
  have hp2 : L ^ θ * L ^ (2 * κ) = L ^ (θ + 2 * κ) :=
    (Real.rpow_add hLp _ _).symm
  have hp3 : L ^ κ * L ^ δ * L ^ δ = L ^ (θ + 2 * κ) := by
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    congr 1
    dsimp [δ]
    ring
  have ht1 : Real.log (31 * 514) ≤ L ^ (θ + 2 * κ) / 2 := by
    exact par_log_constant.trans (by linarith only [h20])
  have ht2 : 2 * (K0 : ℝ) * L ^ (κ + θ) ≤ L ^ (θ + 2 * κ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left h4K
      (show 0 ≤ L ^ (κ + θ) from (Real.rpow_pos_of_pos hLp _).le)
    nlinarith only [hm, hp1]
  have ht3 : cθ * L ^ θ ≤ L ^ (θ + 2 * κ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left h2c hθ0
    nlinarith only [hm, hp2]
  have hlog5 : Real.log (5 * L) ≤ (5 : ℝ) ^ δ * L ^ δ / δ := by
    have ht := Real.log_le_rpow_div (show 0 ≤ 5 * L by positivity) hδ
    rwa [Real.mul_rpow (by norm_num) hLp.le] at ht
  have ht4 : 2 * (K0 : ℝ) * L ^ κ * Real.log (5 * L) ≤
      L ^ (θ + 2 * κ) / 2 := by
    calc
      _ ≤ 2 * (K0 : ℝ) * L ^ κ * ((5 : ℝ) ^ δ * L ^ δ / δ) :=
        mul_le_mul_of_nonneg_left hlog5 (by positivity)
      _ = (4 * (K0 : ℝ) * (5 : ℝ) ^ δ / δ) * (L ^ κ * L ^ δ) / 2 := by ring
      _ ≤ L ^ δ * (L ^ κ * L ^ δ) / 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4δ (by positivity)) (by norm_num)
      _ = L ^ (θ + 2 * κ) / 2 := by rw [← hp3]; ring
  have hlog5pos : 0 ≤ Real.log (5 * L) := Real.log_nonneg (by linarith)
  have ht2' : (K0 : ℝ) * ((J : ℝ) + 1) * L ^ θ ≤ L ^ (θ + 2 * κ) / 2 := by
    calc
      _ ≤ 2 * K0 * L ^ κ * L ^ θ := mul_le_mul_of_nonneg_right hn hθ0
      _ = 2 * (K0 : ℝ) * L ^ (κ + θ) := by rw [Real.rpow_add hLp]; ring
      _ ≤ _ := ht2
  obtain ⟨hbpos, hble⟩ := par_logb_bound hA hL2 hAlog
  have hblog : Real.log (Real.logb 2 (16 * A)) ≤ Real.log (5 * L) :=
    Real.log_le_log hbpos hble
  have ht4' : (K0 : ℝ) * ((J : ℝ) + 1) * Real.log (Real.logb 2 (16 * A)) ≤
      L ^ (θ + 2 * κ) / 2 := by
    calc
      _ ≤ (K0 : ℝ) * ((J : ℝ) + 1) * Real.log (5 * L) :=
        mul_le_mul_of_nonneg_left hblog (by positivity)
      _ ≤ 2 * K0 * L ^ κ * Real.log (5 * L) :=
        mul_le_mul_of_nonneg_right hn hlog5pos
      _ ≤ _ := ht4
  have hdpos : 0 < d0 := by linarith
  have hYpos : 0 < Y := by linarith
  have hp : 1 / 2 < d0 * Y := by
    nlinarith only [mul_le_mul_of_nonneg_left hY hdpos.le, hd]
  have hupper :
      31 * (512 * (d0 * Y) + 1) * Real.logb 2 (16 * A) ^ (K0 * (J + 1)) ≤
      (31 * 514) * d0 * Y * Real.logb 2 (16 * A) ^ (K0 * (J + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [hp]
  have hlogupper : Real.log
      ((31 * 514) * d0 * Y * Real.logb 2 (16 * A) ^ (K0 * (J + 1))) ≤ 2 * (R : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hYpos.ne',
      Real.log_mul (by norm_num) hdpos.ne', Real.log_pow]
    push_cast
    calc
      _ ≤ L ^ (θ + 2 * κ) / 2 + L ^ (θ + 2 * κ) / 2 +
          L ^ (θ + 2 * κ) / 2 + L ^ (θ + 2 * κ) / 2 :=
        add_le_add (add_le_add (add_le_add ht1 (hdlog.trans ht2')) (hYlog.trans ht3)) ht4'
      _ = 2 * L ^ (θ + 2 * κ) := by ring
      _ ≤ 2 * (R : ℝ) := mul_le_mul_of_nonneg_left hRle (by norm_num)
  constructor
  · have hr : (2 : ℝ) ≤ R := by linarith only [h20, hRle]
    exact_mod_cast hr
  · exact hupper.trans ((Real.log_le_iff_le_exp (by positivity)).mp hlogupper)

end EnginePairPlan
