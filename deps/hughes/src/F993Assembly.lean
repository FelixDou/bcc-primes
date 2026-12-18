import TypeIAssemblyDefs972
import CofPins
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL CofTypeI959 CofTypeICoarse959 CofTypeIAssembly972
namespace F993TypeIProof

private theorem tuple_coprime {X : Data} {x θ f : ℝ} {B : ℕ}
    (hB : 0 < B) (hBands : TypeI.Bands X x θ f) (hf : (B : ℝ) ≤ f)
    (a : Tup X) : Nat.Coprime (TypeI.av a) B := by
  have hp : ∀ i : Fin X.K, Nat.Coprime (a i).val B := by
    intro i
    have hprime : Nat.Prime (a i).val := (Finset.mem_filter.mp (a i).property).2
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    have hle : (a i).val ≤ B := Nat.le_of_dvd hB hd
    have hlt := (hBands.2.2 i (a i).val (a i).property).1
    have hleR : ((a i).val : ℝ) ≤ (B : ℝ) := by exact_mod_cast hle
    linarith
  have hprod : ∀ s : Finset (Fin X.K), Nat.Coprime (∏ i ∈ s, (a i).val) B := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (hp i).mul_left ih
  simpa only [TypeI.av] using hprod Finset.univ

/-- Exact external binder order for the future `pg lean n81 --uses ...` submission.
Only statements are imported. In particular none of the old local proof files is imported. -/
theorem typeI_of
    (hPrime : CofPlan.PrimeBounds) (hFb : CofPlan.FbTau)
    (hSum : SummatoryTau) (hMom : HigherMoments) (hCoeff : Coefficients)
    (hTrunc : Truncation) (hRes : ResidueClasses) (hAffine : AffineProgression)
    (hClass : ClassSplit) (hLoss : ClassLoss) (hTail : FixedPrimeTail)
    (hVr : VrFactor) (hPair : PairIdentity) (hCorrection : PairCorrectionBound)
    (hSmooth : SmoothFactorBound) (hMain : MainBound)
    (hRegroup : Regroup) (hError : ClassError) (hClassMain : ClassMain) (hLarge : LargeTail)
    (hBands : CofBridge.BandsOf) (hVb : CofBridge.VbOf) (hSig : CofPins.SigNorm) :
    CofPlan.TypeITerm := by
  intro hTypeI hAp hRough hVIn c κ θ A fa hc hκ hθ hrange hA hfa K0 hK0
  have hκ1 : κ < 1 := by linarith
  have hθ1 : θ < 1 := by linarith
  obtain ⟨v1, W0, hmass⟩ := hVb hVIn c hc
  obtain ⟨b, hb, herr⟩ := hError hCoeff hLoss hTypeI K0 θ κ A fa v1 hK0 hθ hθ1 hA hfa
  refine ⟨max 1 (10 * b), ?_⟩
  intro Cflat hCflat ν hν
  have hCf1 : 1 ≤ Cflat := (le_max_left 1 (10 * b)).trans hCflat
  have hCf10 : 10 * b ≤ Cflat := (le_max_right 1 (10 * b)).trans hCflat
  have hCfpos : 0 < Cflat := lt_of_lt_of_le zero_lt_one hCf1
  obtain ⟨Ce, xe, he⟩ := herr Cflat hCf1 hCf10 ν hν
  obtain ⟨Cm, xm, hm⟩ := hClassMain hLoss hVr hPair hCorrection hSmooth hMain hAp hRough
    K0 θ κ A b fa v1 hK0 hθ hθ1 hκ hκ1 hA hb hfa Cflat hCfpos ν hν
  obtain ⟨Cl, xl, hl⟩ := hLarge hCoeff hSum hTail hAp K0 θ κ A fa v1
    hK0 hθ hθ1 hA hfa Cflat hCfpos ν hν
  obtain ⟨Ct, xt, ht⟩ := hTrunc hPrime hFb hSum hMom hCoeff κ A fa ν hκ hκ1 hA hfa
  let D : ℝ := max W0 2
  let B : ℕ := badModulus fa ν
  let xaux : ℝ := max (Real.exp (Real.exp D))
    (max (Real.exp (max 1 (B : ℝ))) ((ν.natAbs : ℝ) + 2))
  refine ⟨Ct + Ce + Cm + Cl, max xaux (max xt (max xe (max xm xl))), ?_⟩
  intro x hx X hX ξ γ g hband hξ hγ hg
  have hxaux : xaux ≤ x := (le_max_left _ _).trans hx
  have hxt : xt ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hxe : xe ≤ x := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))).trans hx
  have hxm : xm ≤ x := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hx
  have hxl : xl ≤ x := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hx
  have hxband : Real.exp (Real.exp D) ≤ x := (le_max_left _ _).trans hxaux
  have hxB : Real.exp (max 1 (B : ℝ)) ≤ x :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hxaux
  have hxν : (ν.natAbs : ℝ) + 2 ≤ x :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hxaux
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxband
  have hD : 2 ≤ D := le_max_right _ _
  have hLexp : Real.exp D ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxband
  have hL1 : 1 < Real.log x :=
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith)) hLexp
  have hLL : D ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hLexp
  have hw : ∀ i : Fin X.K, W0 ≤ X.w i := by
    intro i
    have hLLpos : 0 ≤ Real.log (Real.log x) := by linarith
    have hmult := mul_le_mul_of_nonneg_right hCf1 hLLpos
    have hWi := hband.2.2.1 i
    have hWD : W0 ≤ D := le_max_left _ _
    nlinarith
  have hBandI : TypeI.Bands X x θ (Real.log x ^ Cflat) :=
    hBands c θ Cflat x hc hCfpos hL1 X hband.1 hband.2.1 hband.2.2.1 hband.2.2.2
  have hV : ∀ i : Fin X.K, Vb X i ≤ v1 := hmass X hband.1 hw
  have hLbound : max 1 (B : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxB
  have hBf : (B : ℝ) ≤ Real.log x ^ Cflat := calc
    (B : ℝ) ≤ Real.log x := (le_max_right _ _).trans hLbound
    _ = Real.log x ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ Real.log x ^ Cflat := Real.rpow_le_rpow_of_exponent_le (by linarith) hCf1
  have hBpos : 0 < B := by
    dsimp [B, badModulus]
    exact Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hν)
  have hcoprime : ∀ a : Tup X, Nat.Coprime (TypeI.av a) (badModulus fa ν) :=
    tuple_coprime hBpos hBandI hBf
  have hx1 : 1 ≤ x := by
    have hνnonneg : 0 ≤ (ν.natAbs : ℝ) := by positivity
    linarith
  have hfloor : ν.natAbs + 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hxν)
  have hfloorI : (ν.natAbs : ℤ) + 2 ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast hfloor
  have hfaI : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
  have hmul : (⌊x⌋₊ : ℤ) + 1 ≤ (fa : ℤ) * ((⌊x⌋₊ : ℤ) + 1) := by
    have hfloornonneg : (0 : ℤ) ≤ ⌊x⌋₊ := by positivity
    nlinarith
  have hnubound : -(ν.natAbs : ℤ) ≤ ν := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le ν
  have hlo : (1 : ℤ) ≤ (fa : ℤ) * (⌊x⌋₊ + 1) + ν := by linarith
  have hsig : ∀ n, ‖sig ξ n‖ ≤ 1 := hSig ξ (fun p _ => hξ p)
  have hdec := hRegroup hCoeff hRes hAffine hClass X ξ γ g x κ A fa ν hx1 hA hfa hν hlo hg hcoprime
  have htr := ht x hxt X ξ γ g hBandI.2.1 hξ hγ hg
  have her := he x hxe X hX (sig ξ) γ g hBandI hV hsig hγ hg
  have hma := hm x hxm X hX (sig ξ) γ g hBandI hV hBf hsig hγ hg
  have hla := hl x hxl X hX (sig ξ) γ g hBandI hV hBf hsig hγ hg
  have heq : CofPlan.Sfa X ξ γ fa ν x (CofPlan.c2 x κ g) =
      ((CofPlan.Sfa X ξ γ fa ν x (CofPlan.c2 x κ g) -
        CofPlan.Sfa X ξ γ fa ν x (truncated x κ g)) +
       (classLeft X (sig ξ) γ g x κ A fa ν - classMain X (sig ξ) γ g x κ A b fa ν)) +
        classMain X (sig ξ) γ g x κ A b fa ν + largePart X (sig ξ) γ g x κ A fa ν := by
    rw [hdec]
    abel
  calc
    ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c2 x κ g)‖ = ‖_‖ := congrArg norm heq
    _ ≤ ((‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c2 x κ g) -
          CofPlan.Sfa X ξ γ fa ν x (truncated x κ g)‖ +
          ‖classLeft X (sig ξ) γ g x κ A fa ν - classMain X (sig ξ) γ g x κ A b fa ν‖) +
          ‖classMain X (sig ξ) γ g x κ A b fa ν‖) + ‖largePart X (sig ξ) γ g x κ A fa ν‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))) (le_refl _))
    _ ≤ ((Ct * x * Real.log x ^ (-A) + Ce * x * Real.log x ^ (-A)) +
        Cm * x * Real.log x ^ (-A)) + Cl * x * Real.log x ^ (-A) :=
      add_le_add (add_le_add (add_le_add htr her) hma) hla
    _ = (Ct + Ce + Cm + Cl) * x * Real.log x ^ (-A) := by ring

end F993TypeIProof
