import Cof2PlanB

/-! Local root proof, NOT submitted: `Cof2PlanB.Root`, i.e. `Cof2.Main` from the seven plan
statements. Exponent bookkeeping: `B1 = 3A + 3|C3| + |c0| + 3`, `B = 2 B1`, `C_♭0 = max(C_♭0(T3Engine), 10 B1 + 1)`. -/

namespace AuditNoShiu

open Dirty EngineEnd Finset Cof2Plan

lemma absorb {a C s t : ℝ} (h : a ≤ C * s) (hs : 0 ≤ s) (hst : s ≤ t) : a ≤ |C| * t :=
  le_trans h (le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) hs)
    (mul_le_mul_of_nonneg_left hst (abs_nonneg C)))

lemma expo {L A C3 B1 : ℝ} (hL : 1 ≤ L) (hB : 3 * A + 3 * C3 ≤ B1) :
    L ^ C3 * (L ^ B1) ^ (-(1 / 3 : ℝ)) ≤ L ^ (-A) := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  rw [← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

lemma tri (a b c d e f g h i j k : ℂ) :
    ‖a + b + c + d + e - f - g - h + i - j + k‖ ≤
      ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ + ‖i‖ + ‖j‖ + ‖k‖ := by
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_sub_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_sub_le _ _).trans ?_; gcongr
  refine (norm_sub_le _ _).trans ?_; gcongr
  refine (norm_sub_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  exact norm_add_le _ _

theorem rootNoShiu : Cof2Plan.Vaughan → Cof2Plan.PrimePower → Cof2PlanB.ModelTypeI → Cof2Plan.T12Trunc →
    Cof2Plan.T3Engine → Cof2Plan.T12TypeI → Cof2Plan.VrMain →
    EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody → EngineAsm.VIn →
    Cof2.Cof2Body := by
  intro hV hPP hM hTr h3 hT hR hE hTI hAp hRA hVIn A hA
  obtain ⟨C3, hC3⟩ := hT hTI hAp hVIn
  obtain ⟨c0, hc0⟩ := hR hRA hVIn
  refine ⟨2 * (3 * A + 3 * |C3| + |c0| + 3), ?_⟩
  intro c κ θ fa hc hκ hθ hθκ hfa
  obtain ⟨K0, hK0, Cf3, hCf3⟩ := h3 hE c κ θ A fa hc hκ hθ hθκ hA hfa
  refine ⟨K0, hK0, max Cf3 (10 * (3 * A + 3 * |C3| + |c0| + 3) + 1), ?_⟩
  intro Cflat hCflat ν hν
  set B1 : ℝ := 3 * A + 3 * |C3| + |c0| + 3 with hB1def
  have hB1 : 0 ≤ B1 := by positivity
  have hB3 : 3 ≤ B1 := by
    rw [hB1def]; have := abs_nonneg C3; have := abs_nonneg c0; linarith
  have hCf : 10 * B1 + 1 ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCf0 : 0 < Cflat := by linarith
  have hAc : A + c0 ≤ B1 := by
    have := le_abs_self c0; have := abs_nonneg C3; linarith
  have hAC : 3 * A + 3 * C3 ≤ B1 := by
    have := le_abs_self C3; have := abs_nonneg c0; linarith
  obtain ⟨C1, x1, h1⟩ := hPP c κ θ A fa K0 hc hκ hθ hθκ hA hfa Cflat hCf0 ν hν
  obtain ⟨C2, x2, h2⟩ := hCf3 Cflat (le_trans (le_max_left _ _) hCflat) ν hν
  obtain ⟨C4, x4, h4⟩ := hTr c κ θ A fa K0 hc hκ hθ hθκ hA hfa Cflat hCf0 ν hν
  obtain ⟨C5, x5, h5⟩ := hM.2.2 c κ θ A fa K0 hc hκ hθ hθκ hA hfa Cflat hCf0 ν hν
  obtain ⟨C6, x6, h6⟩ := hC3 c κ θ fa K0 B1 hc hκ hθ hθκ hfa hK0 hB1 Cflat hCf0 (by linarith) ν hν
  obtain ⟨C7, x7, h7⟩ := hc0 c κ θ A fa K0 B1 hc hκ hθ hθκ hA hfa hK0 hAc Cflat hCf0 ν hν
  refine ⟨|C1| + |C2| + |C4| + |C5| + 4 * |C6| + 3 * |C7|,
    max (max (max x1 x2) (max x4 x5)) (max (max x6 x7) (Real.exp 1)), ?_⟩
  intro x hx X hXK ξ γ w hb hsp hfl hth hξ hγ hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx)
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx)
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx)
  have hx5 : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx)
  have hx6 : x6 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hx)
  have hx7 : x7 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hx)
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hxone : 1 ≤ x := le_trans (by have := Real.add_one_le_exp 1; linarith) hxe
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := lt_of_lt_of_le one_pos hL
  have hLw : Real.log x ≤ w := by
    have : Real.log x ^ (1 : ℝ) ≤ Real.log x ^ (2 * B1) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    rw [Real.rpow_one] at this; linarith
  have hbh : BandHyp c θ Cflat x X := ⟨hb, hsp, hfl, hth⟩
  have hs : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hxpos.le (Real.rpow_nonneg hL0.le _)
  -- the eleven pieces
  have e1 := absorb (le_of_le_of_eq (h1 x hx1 X hXK ξ γ hbh hξ hγ) (by ring)) hs le_rfl
  have e2 := absorb (le_of_le_of_eq (h2 x hx2 X hXK ξ γ hbh hξ hγ) (by ring)) hs le_rfl
  have e4 := absorb (le_of_le_of_eq (h4 x hx4 X hXK ξ γ hbh hξ hγ) (by ring)) hs le_rfl
  have e5 := absorb (le_of_le_of_eq (h5 x hx5 X hXK ξ γ w hbh hξ hγ hLw hw2) (by ring)) hs le_rfl
  obtain ⟨f1, f2, f3, f4⟩ := h6 x hx6 X hXK ξ γ w hbh hξ hγ hLw hw2
  obtain ⟨g1, g2, g3⟩ := h7 x hx7 X hXK ξ γ w hbh hξ hγ hw1 hw2
  have hst : x * (Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) ≤ x * Real.log x ^ (-A) :=
    mul_le_mul_of_nonneg_left (expo hL hAC) hxpos.le
  have hs6 : 0 ≤ x * (Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) :=
    mul_nonneg hxpos.le (mul_nonneg (Real.rpow_nonneg hL0.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg hL0.le _) _))
  have k1 := absorb (le_of_le_of_eq f1 (by ring)) hs6 hst
  have k2 := absorb (le_of_le_of_eq f2 (by ring)) hs6 hst
  have k3 := absorb (le_of_le_of_eq f3 (by ring)) hs6 hst
  have k4 := absorb (le_of_le_of_eq f4 (by ring)) hs6 hst
  have m1 := absorb (le_of_le_of_eq g1 (by ring)) hs le_rfl
  have m2 := absorb (le_of_le_of_eq g2 (by ring)) hs le_rfl
  have m3 := absorb (le_of_le_of_eq g3 (by ring)) hs le_rfl
  -- the exact decomposition
  have hVa := hV x κ (fun n => TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) hxone
  have hsplit : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) =
      Sn X ξ γ fa ν x (pp x κ) + Sn X ξ γ fa ν x (t3 x κ)
      + (Sn X ξ γ fa ν x (t1 x κ) - Sn X ξ γ fa ν x (t2 x κ) -
          (TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) +
            TI X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) - TI X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν)))
      + (TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) -
          MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) (Real.log x ^ B1))
      + (TI X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) -
          MT X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) (Real.log x ^ B1))
      - (TI X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) -
          MT X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) (Real.log x ^ B1))
      - (TI X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) -
          MT X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) (Real.log x ^ B1))
      - (Sn X ξ γ fa ν x (Cof2.Lw w) - TI X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w))
      + MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) (Real.log x ^ B1)
      - MT X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) (Real.log x ^ B1)
      + (MT X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) (Real.log x ^ B1) -
          MT X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) (Real.log x ^ B1)) := by
    have hdiff : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) =
        (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) - Sn X ξ γ fa ν x (Cof2.Lw w) := by
      unfold Sn
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; ring
    rw [hdiff, hVa]
    unfold Sn
    ring
  rw [hsplit]
  -- triangle inequality, eleven terms
  have ht : (|C1| + |C2| + |C4| + |C5| + 4 * |C6| + 3 * |C7|) * x * Real.log x ^ (-A) =
      |C1| * (x * Real.log x ^ (-A)) + |C2| * (x * Real.log x ^ (-A)) + |C4| * (x * Real.log x ^ (-A)) +
      |C5| * (x * Real.log x ^ (-A)) + 4 * (|C6| * (x * Real.log x ^ (-A))) +
      3 * (|C7| * (x * Real.log x ^ (-A))) := by ring
  rw [ht]
  refine (tri _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith [e1, e2, e4, e5, k1, k2, k3, k4, m1, m2, m3]

end AuditNoShiu
