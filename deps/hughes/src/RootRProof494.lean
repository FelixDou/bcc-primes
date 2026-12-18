import RootRBridge494

namespace RootR494
open Reg Count Dirty Engine EngineRoot RootDecomp479
open scoped BigOperators
open MeasureTheory

/-- The R target from exactly the ten frozen decomposition statements. -/
theorem target
    (hPath : PathBound) (hArith : ArithPath) (hClass : PathClassMap)
    (hModel : ModelIntegral) (hSlab : SlabEstimate) (hMass : PathMass)
    (hIm : ImZero) (hFacts : HypFacts) (hParam : Param) (hEmpty : EmptyWindow461) :
    EngineRoot.R := by
  classical
  intro ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψm T0 ψ
    hν hc hκ hθ hexp hA0 hCf hcY hcθ hψ hψsupp
  obtain ⟨v0, Lh, hv0, hfacts⟩ :=
    hFacts ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hν hc hκ hθ hCf hcθ
  obtain ⟨C0, hC0, hslab⟩ := hSlab
  refine ⟨32 + 1024 * (|(ν : ℝ)| + 1) * max T0 0, ?_⟩
  intro Cpos hpos
  have hCpos : 0 ≤ Cpos := le_trans (by positivity) hpos
  obtain ⟨Lp, hpar⟩ := hParam ν K0 κ θ cθ (max ηm 0) (max ψm 0) Cpos C0 v0
    hK0 hκ hθ hexp hcθ (le_max_right _ _) (le_max_right _ _) hCpos hC0 hv0
  let Lcut : ℝ := max Lh (max Lp (6 * Real.log 2))
  refine ⟨Real.exp Lcut, ?_⟩
  intro x hx X hX k A B R Xf hHyp hR hRupper hA hB hXf
  let L := Real.log x
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hcut : Lcut ≤ L := by
    dsimp [L]
    rw [← Real.log_exp Lcut]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hLh : Lh ≤ L := le_trans (le_max_left _ _) hcut
  have hLp : Lp ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcut
  have hLsix : 6 * Real.log 2 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcut
  have hLzero : 0 ≤ L := le_trans (by positivity) hLsix
  have hpower : x ^ (1 / 6 : ℝ) = Real.exp (L / 6) := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    dsimp [L]
    ring
  have hAe : Real.exp (L / 6) ≤ A := by simpa only [hpower] using hA
  have hBe : Real.exp (L / 6) ≤ B := by simpa only [hpower] using hB
  have htwo : 2 ≤ Real.exp (L / 6) := by
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (L / 6) := Real.exp_le_exp.mpr (by linarith)
  have hA2 : 2 ≤ A := le_trans htwo hAe
  have hB2 : 2 ≤ B := le_trans htwo hBe
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hAB : 0 ≤ A * B := le_of_lt (mul_pos hApos hBpos)
  by_cases hw : NoOmissionWindow461 X k
  · obtain ⟨hz, _, hzModel⟩ := hEmpty X k ν A B L A0 R hw hR
    obtain ⟨hint, hzInt⟩ := hzModel (Cpos * R * k.d0 * k.Y) Xf hXf
    refine ⟨hint, ?_⟩
    change ‖momentA X k L A0 ν A B R - _‖ ≤ _
    rw [hz, hzInt]
    simp only [mul_zero, Complex.ofReal_zero, sub_self, norm_zero]
    positivity
  obtain ⟨hprimes, hdisj, hV, hY, hYup, hJ, hd⟩ := hfacts L hLh X hX k hHyp
  have hwin : ∃ G : Finset (Site X), IsG (setup X) G ∧
      ∃ Dd : ℕ, IsOmission X G Dd ∧ k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 := by
    simpa only [NoOmissionWindow461, not_forall, not_imp, not_not, exists_prop] using hw
  obtain ⟨hdpos, hdup⟩ := hd hwin
  have hd0 : 0 ≤ k.d0 := by linarith
  have hY0 : 0 ≤ k.Y := by linarith
  let T : ℝ := Cpos * R * k.d0 * k.Y
  let Pmax : ℝ := Real.exp (L ^ θ)
  let M : ℕ := ⌈Real.exp (L / 3600)⌉₊
  let err : ℝ := slabErr C0 A B (Pmax ^ ((2 * R + 1) * X.K * (X.J + 1))) T M
    (nbBound ν X.K R (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K))) ν
  let mass : ℝ := massExpl X.K X.J R v0 Pmax T (max ηm 0) (max ψm 0)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hPmax : 1 ≤ Pmax := by
    have hh := Real.exp_le_exp.mpr (Real.rpow_nonneg hLzero θ)
    simpa only [Real.exp_zero] using hh
  have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have hKpsi : k.ψ1 = ψ := hHyp.2.2.2.2.2.2
  have hcmp : k.cmp = cmpM1 L A0 k.Y := hHyp.2.2.2.1
  have hKsupp : ∀ y, T0 < |y| → k.ψ1 y = 0 := by
    intro y hy
    rw [hKpsi]
    exact hψsupp y hy
  have hBound : PathBoundAt ν k A B T R :=
    hPath ν T0 Cpos k A B R hKsupp hpos hY hApos hR
  have hcoprime : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν := by
    intro i q hq
    exact (hprimes i q (Finset.mem_filter.mp hq).1).2.2
  have har := hArith X k L A0 ν A B T R hν hApos hBpos hR hcoprime hcmp hBound
  obtain ⟨hint, hmodel⟩ := hModel X k ν A B T R Xf hR hXf
  have hm : C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤ mass := by
    apply hMass X k ν T L A0 (max ηm 0) (max ψm 0) v0 Pmax R hcmp
    · intro y
      exact le_trans (hHyp.2.2.2.2.1 y) (le_max_left _ _)
    · intro y
      rw [hKpsi]
      exact le_trans (hψ y) (le_max_left _ _)
    · exact hv0
    · exact hV
    · exact hPmax
    · intro i q hq
      exact (hprimes i q hq).2.1
    · exact hT
  have he : 0 ≤ err := slabErr_nonneg C0 A B _ T M _ ν hC0 hApos.le hBpos.le hT
  have herrors : ∀ p ∈ closedPaths X ν T R, Coherent X R p →
      |((Ncount X k ν A B R p : ℕ) : ℝ) - mainN X k ν A B R p| ≤ A * B * err := by
    intro p hp hcoh
    exact hslab X k ν A B T Pmax R M p hA2 hB2 hν hY hM hPmax hR
      hprimes hdisj hp hcoh
  have hparam : mass * err ≤ Real.exp (-(L / 4000)) := by
    dsimp [mass, err, T, Pmax, M]
    rw [hX]
    exact hpar L hLp X.J R k.Y k.d0 A B hJ hR hRupper hY hYup hdpos hdup hAe hBe
  refine ⟨hint, ?_⟩
  have hcerror := compare X k L A0 ν A B T R Xf mass err har
    (hClass.2 X k ν A B R) (hIm X k L A0 ν A B R) hmodel herrors hm hAB he
  calc
    _ ≤ A * B * (mass * err) := hcerror
    _ ≤ A * B * Real.exp (-(L / 4000)) := mul_le_mul_of_nonneg_left hparam hAB
    _ = A * B * x ^ (-(1 / 4000 : ℝ)) := by
      rw [Real.rpow_def_of_pos hxpos]
      congr 2
      dsimp [L]
      ring

end RootR494
