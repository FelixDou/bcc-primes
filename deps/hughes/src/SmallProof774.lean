import ArcL2Plan

/-! SmallPart (n20), the paper line 1077. Adapted from the locally checked
unit proof recorded on n20, under fresh namespace and declaration names.
The only analytic input is the MvMajBody premise of the unchanged frozen target.
The proof uses integrability of the continuous majorant, without assuming
continuity or integrability of the unrestricted Ps cutoff integrand. -/

open ArcsMV ArcsAL MeasureTheory

namespace ArcsALSmall774

lemma dpolyContinuous774 (N : ℕ) (a : ℕ → ℂ) : Continuous (fun t : ℝ => dpoly N a t) := by
  unfold dpoly
  refine continuous_finset_sum _ (fun n hn => ?_)
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  exact continuous_const.mul
    (Continuous.const_cpow (Complex.continuous_ofReal.mul continuous_const) (Or.inl hn0))

theorem smallPart774 : ArcsALPlan.SmallPart := by
  intro hMV As Bt C cX hAs hBt hC hcX
  obtain ⟨K, x0, hK⟩ := hMV C cX hC hcX
  refine ⟨3 * max K 0, max x0 (Real.exp 1), by positivity, ?_, ?_⟩
  · exact le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) (le_max_right _ _)
  intro x hx M N P u q s0 χm χk Pset w α β hs0 hM hN hMN hαs hαn hβs hβn
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hxe
  have hLpos : 0 < Real.log x := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hs0pos : (0:ℝ) < s0 := by exact_mod_cast hs0
  set L := Real.log x with hLdef
  have hLBt : 1 ≤ L ^ Bt := Real.one_le_rpow hL hBt.le
  set H := M * N * L ^ Bt with hHdef
  have hHpos : 0 < H := by positivity
  have hmv := hK x hx0 M N (-H) (2 * H) q s0 χm χk α β hs0 hM hN hMN (by linarith)
    hαs hαn hβs hβn
  rw [show -H + 2 * H = H by ring] at hmv
  have hcontMal : Continuous (fun t => Mal M q s0 χm α t) := by
    unfold Mal; exact continuous_const.mul (dpolyContinuous774 _ _)
  have hcontNbe : Continuous (fun t => Nbe N q χk β t) := by
    unfold Nbe; exact continuous_const.mul (dpolyContinuous774 _ _)
  have hcontG : Continuous
      (fun t => (L ^ (-As)) ^ 2 * ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) :=
    continuous_const.mul ((hcontMal.mul hcontNbe).norm.pow 2)
  have hle : (∫ t in (-H)..H, if ‖Ps P Pset w (t + u)‖ ≤ L ^ (-As) then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0)
      ≤ ∫ t in (-H)..H, (L ^ (-As)) ^ 2 * ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => by
        dsimp only [Pi.zero_apply]
        split_ifs <;> positivity)
    · exact (hcontG.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun t => by
        dsimp only
        split_ifs with h
        · rw [norm_mul, mul_pow]
          have h1 : ‖Ps P Pset w (t + u)‖ ^ 2 ≤ (L ^ (-As)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
          calc ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
              = ‖Ps P Pset w (t + u)‖ ^ 2 * (‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) := by
                ring
            _ ≤ (L ^ (-As)) ^ 2 * (‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) := by gcongr
        · positivity)
  rw [intervalIntegral.integral_const_mul] at hle
  have hfac : (L ^ (-As)) ^ 2 = L ^ (-2 * As) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hLpos.le]; congr 1; ring
  have h1T : 2 * H / (M * N) = 2 * L ^ Bt := by
    rw [hHdef]; field_simp
  have key : K * (1 + 2 * L ^ Bt) ≤ 3 * max K 0 * L ^ Bt := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left K 0)
      (by positivity : (0:ℝ) ≤ 1 + 2 * L ^ Bt)
    nlinarith [le_max_right K 0, hLBt]
  have hsplit : L ^ (-2 * As + 2 * C + 4 + Bt) = L ^ (-2 * As) * L ^ (2 * C + 4) * L ^ Bt := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
  have hP : 0 ≤ L ^ (-2 * As) * L ^ (2 * C + 4) / s0 := by positivity
  calc _ ≤ _ := hle
    _ ≤ (L ^ (-As)) ^ 2 * (K * L ^ (2 * C + 4) / s0 * (1 + 2 * H / (M * N))) :=
        mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = (L ^ (-2 * As) * L ^ (2 * C + 4) / s0) * (K * (1 + 2 * L ^ Bt)) := by
        rw [hfac, h1T]; ring
    _ ≤ (L ^ (-2 * As) * L ^ (2 * C + 4) / s0) * (3 * max K 0 * L ^ Bt) :=
        mul_le_mul_of_nonneg_left key hP
    _ = 3 * max K 0 * L ^ (-2 * As + 2 * C + 4 + Bt) / s0 := by
        rw [hsplit]; ring

end ArcsALSmall774
