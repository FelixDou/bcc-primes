import AnalyticTools984
import ClassMainNorm984
import ClassSum984
import Scalar984
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL CofTypeI959 CofTypeICoarse959 CofTypeIAssembly972
namespace CofClassMain984

theorem main : ClassMain := by
  intro hLoss hVr hPair hCorr hSmooth hMain hAp hRough K0 θ κ A b fa v1 hK hθ hθ1 hκ hκ1 hA hb hfa
  intro Cflat hCf ν hν
  let Ap : ℝ := b+(5*A+27)/2
  let H : ℝ := 2*b+5*A+29
  have hApr : 0 < Ap := by dsimp [Ap]; linarith
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hbH : b ≤ H := by dsimp [H]; linarith
  obtain ⟨CD0,xD,hD⟩ := hRough κ (4*(fa : ℝ)) Ap hκ hκ1 (by positivity) hApr
  obtain ⟨CP0,hP⟩ := hCorr
  obtain ⟨CS0,hS⟩ := hSmooth
  obtain ⟨CA,xA,hCA,hProg⟩ := CofAnalyticTools984.progression hAp K0 θ fa v1 ν hK hθ hθ1 hfa hν
  obtain ⟨xG,hGrow⟩ := CofAnalyticTools984.growth κ H (badModulus fa ν) hκ1 hH
  let CD : ℝ := max CD0 0
  let CP : ℝ := max CP0 0
  let CS : ℝ := max CS0 0
  let CV : ℝ := 4*CS*CD^2+16*CS*CP
  let DL : ℝ := (fa : ℝ)*(2*A+11)^3
  have hCD : 0 ≤ CD := le_max_right _ _
  have hCP : 0 ≤ CP := le_max_right _ _
  have hCS : 0 ≤ CS := le_max_right _ _
  have hCV : 0 ≤ CV := by dsimp [CV]; positivity
  have hDL : 0 ≤ DL := by dsimp [DL]; positivity
  refine ⟨2*CA*CV*DL, max ((ν.natAbs : ℝ)+2) (max xA (max xD xG)), ?_⟩
  intro x hx X hX ξ γ g hBands hV hBf hξ hγ hg
  have hxν : (ν.natAbs : ℝ)+2 ≤ x := (le_max_left _ _).trans hx
  have hxA : xA ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hxD : xD ≤ x := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hx
  have hxG : xG ≤ x := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hx
  obtain ⟨hx1,hL1,hZ2,hBZ,hPowZ⟩ := hGrow x hxG
  let L : ℝ := Real.log x
  let Z : ℝ := Rough.Zc x κ
  let R : ℝ := L^b
  let V : ℝ := CV*(L^(2-2*Ap)+L^(4-H))
  have hLp : 0 < L := by linarith
  have hZp : 0 < Z := Real.exp_pos _
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 hb.le
  have hRZ : R ≤ Z := (Real.rpow_le_rpow_of_exponent_le hL1 hbH).trans hPowZ
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hB1 : 1 ≤ badModulus fa ν := by
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hν))
  have hlohi := CofClassError984.endpoints x fa ν hfa hxν
  have hratio : L^(4 : ℝ)/Z ≤ L^(4-H) := by
    calc
      _ ≤ L^(4 : ℝ)/(L^H) := div_le_div_of_nonneg_left (by positivity) (by positivity) hPowZ
      _ = _ := (Real.rpow_sub hLp _ _).symm
  let F : ℕ → ℕ → ℂ := fun u c => TypeI.TMain X (cutoff x)
    (normW x κ g (badModulus fa ν) u) ν (classXi (fa*u) c ξ)
    (classGamma (fa*u) c ν γ) (lower x fa ν) (upper x fa ν) R
  let E : ℝ := R^2*(CA*x)*V
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : ∀ u ∈ smallParts x A fa ν, ∀ c ∈ units fa u, ‖F u c‖ ≤ E := by
    intro u hu c hc
    have huS := (mem_filter.mp hu).2
    have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hvrn : ∀ r ∈ Icc 1 ⌊R⌋₊, ∀ N ∈ Icc (lower x fa ν) (upper x fa ν),
        ‖TypeI.Vr (cutoff x) (normW x κ g (badModulus fa ν) u) r N‖ ≤ V := by
      intro r hr N hN
      have hr1 := (mem_Icc.mp hr).1
      have hrR : (r : ℝ) ≤ R := (by exact_mod_cast (mem_Icc.mp hr).2 : (r : ℝ) ≤ ⌊R⌋₊).trans (Nat.floor_le (by positivity))
      have hN1 := hlohi.1.trans (mem_Icc.mp hN).1
      have hNx : (N : ℝ) ≤ (4*(fa : ℝ))*x :=
        (by exact_mod_cast (mem_Icc.mp hN).2 : (N : ℝ) ≤ upper x fa ν).trans hlohi.2
      have hd : |Rough.Dsum x κ N| ≤ CD*L^(-Ap) :=
        ((hD x hxD N hN1 hNx).1).trans (mul_le_mul_of_nonneg_right (le_max_left CD0 0) (by positivity))
      have hp : |pairCorrection x κ N| ≤ CP*(1+L)^2/Z :=
        (hP x κ N hx1 hZ2).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left CP0 0) (by positivity)) hZp.le)
      have hs : ‖smoothFactor x κ g (badModulus fa ν) u r N‖ ≤ CS*(1+L)^2 :=
        (hS x κ g (badModulus fa ν) u r N hx1 hu1 hg).trans
          (mul_le_mul_of_nonneg_right (le_max_left CS0 0) (by positivity))
      dsimp only [cutoff]
      rw [hVr x κ g (badModulus fa ν) u r N hx1 hB1 hBZ huS hr1 (hrR.trans hRZ), hPair x κ N]
      exact (CofClassMainNorm984.bound _ _ _ L Z Ap CS CD CP hL1 hZp hCS hCD hCP hs hd hp).trans
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hratio) hCV)
    have hf0 := hProg x hxA X hX (L^Cflat)
      (classXi (fa*u) c ξ) (classGamma (fa*u) c ν γ) 1 hBands hV hBf
      (CofClassError984.classXi_norm hξ) (CofClassError984.classGamma_norm hγ)
      (by norm_num) (by simpa only [Nat.cast_one] using (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 9/20)))
    have hf : (∑ N ∈ Icc (lower x fa ν) (upper x fa ν),
        ‖TypeI.Fb X (classXi (fa*u) c ξ) (classGamma (fa*u) c ν γ) N‖) ≤ CA*x := by
      have hmod : ∀ N : ℕ, (N : ℤ) ≡ ν [ZMOD (1 : ℤ)] := fun N => Int.modEq_iff_dvd.mpr (one_dvd _)
      simpa only [Nat.cast_one,hmod,filter_true,div_one] using hf0
    exact hMain X (cutoff x) (lower x fa ν) (upper x fa ν)
      (normW x κ g (badModulus fa ν) u) (classXi (fa*u) c ξ) (classGamma (fa*u) c ν γ) ν
      R V (CA*x) hR1 hV0 (by positivity) hvrn hf
  have hsum := CofClassSum984.bound hLoss x A fa ν hA hL1 F E hE hF
  change ‖classMain X ξ γ g x κ A b fa ν‖ ≤ 2*CA*CV*DL*x*L^(-A)
  change ‖∑ u ∈ smallParts x A fa ν, (TypeI.tau 4 u : ℂ)*∑ c ∈ units fa u, F u c‖ ≤ _
  have hR2 : R^2 = L^(2*b) := by
    dsimp [R]
    rw [← Real.rpow_natCast,← Real.rpow_mul hLp.le]
    norm_num
    congr 1; ring
  have he1 : (4*A+23)+2*b+(2-2*Ap) = -A-2 := by
    have h := CofScalar984.main_exponent A b
    dsimp [Ap]; linarith
  have he2 : (4*A+23)+2*b+(4-H) = -A-2 := by
    have h := CofScalar984.correction_exponent A b
    dsimp [H]; linarith
  calc
    _ ≤ E*((fa : ℝ)*(2*A+11)^3*L^(4*A+23)) := hsum
    _ = (CA*CV*DL)*x*(L^((4*A+23)+2*b+(2-2*Ap))+L^((4*A+23)+2*b+(4-H))) := by
      dsimp [E,V,DL]
      rw [hR2]
      simp only [Real.rpow_add hLp]
      ring
    _ = 2*CA*CV*DL*x*L^(-A-2) := by rw [he1,he2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)

end CofClassMain984
