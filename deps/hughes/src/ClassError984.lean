import ClassSum984
import Scalar984
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL CofTypeI959 CofTypeICoarse959 CofTypeIAssembly972
namespace CofClassErrorFinal984

theorem main : ClassError := by
  intro hCoeff hLoss hBody K0 θ κ A fa v1 hK0 hθ hθ1 hA hfa
  obtain ⟨C2, hBody⟩ := hBody 4 (by norm_num)
  let b : ℝ := 3*(max C2 0+5*A+25)
  have hb : 0 < b := by dsimp [b]; have hm := le_max_right C2 0; linarith
  refine ⟨b, hb, ?_⟩
  intro Cflat hCf1 hCf10 ν hν
  have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
  obtain ⟨Ct, xt, ht⟩ := hBody K0 θ (4*(fa : ℝ)) v1 ν hK0 hθ hθ1 (by positivity) hν
  let Cp : ℝ := max Ct 0
  let D : ℝ := (fa : ℝ)*(2*A+11)^3
  refine ⟨Cp*D, max xt (max (Real.exp 1) ((ν.natAbs : ℝ)+2)), ?_⟩
  intro x hx X hX ξ γ g hBands hV hξ hγ hg
  have hxt : xt ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hxν : (ν.natAbs : ℝ)+2 ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hxe
  let L : ℝ := Real.log x
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hLp : 0 < L := by linarith
  have hR1 : 1 ≤ L^b := Real.one_le_rpow hL1 hb.le
  have hRupper : L^b ≤ (L^Cflat)^(1/10 : ℝ) := by
    rw [← Real.rpow_mul hLp.le]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  have hlohi := CofClassError984.endpoints x fa ν hfa hxν
  let E : ℝ := Cp*x*L^C2*(L^b)^(-(1/3 : ℝ))
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let F : ℕ → ℕ → ℂ := fun u c =>
    TypeI.TLeft X (cutoff x) (normW x κ g (badModulus fa ν) u) ν
      (classXi (fa*u) c ξ) (classGamma (fa*u) c ν γ) (lower x fa ν) (upper x fa ν) -
    TypeI.TMain X (cutoff x) (normW x κ g (badModulus fa ν) u) ν
      (classXi (fa*u) c ξ) (classGamma (fa*u) c ν γ) (lower x fa ν) (upper x fa ν) (L^b)
  have hF : ∀ u ∈ smallParts x A fa ν, ∀ c ∈ units fa u, ‖F u c‖ ≤ E := by
    intro u hu c hc
    have hu1 : 1 ≤ u := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hnorm : ∀ z : ℕ, ‖normW x κ g (badModulus fa ν) u z‖ ≤ (TypeI.tau 4 z : ℝ)*L^(4 : ℝ) := by
      intro z
      exact (CofClassError984.normalized_bound hCoeff hx1 hg _ _ hu1 z).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 4)))
    have h := ht x hxt X hX (L^Cflat) (L^b)
      (classXi (fa*u) c ξ) (classGamma (fa*u) c ν γ)
      (normW x κ g (badModulus fa ν) u) (lower x fa ν) (upper x fa ν)
      hBands hV hR1 hRupper (CofClassError984.classXi_norm hξ)
      (CofClassError984.classGamma_norm hγ) hlohi.1 hlohi.2
      (fun z hz => CofClassError984.normalized_coprime hz) hnorm
    change ‖F u c‖ ≤ Ct*x*L^C2*(L^b)^(-(1/3 : ℝ)) at h
    apply h.trans
    dsimp [E]
    gcongr
    exact le_max_left _ _
  have heq : classLeft X ξ γ g x κ A fa ν - classMain X ξ γ g x κ A b fa ν =
      ∑ u ∈ smallParts x A fa ν, (TypeI.tau 4 u : ℂ)*∑ c ∈ units fa u, F u c := by
    unfold classLeft classMain
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    rw [← mul_sub, ← sum_sub_distrib]
  rw [heq]
  have hsum := CofClassSum984.bound hLoss x A fa ν hA hL1 F E hE hF
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hexp : C2+(4*A+23)+b*(-(1/3 : ℝ)) ≤ -A := by
    have h := CofScalar984.error_exponent A C2
    dsimp [b]
    linarith
  calc
    _ ≤ E*((fa : ℝ)*(2*A+11)^3*L^(4*A+23)) := hsum
    _ = (Cp*D)*x*L^(C2+(4*A+23)+b*(-(1/3 : ℝ))) := by
      dsimp [E, D]
      rw [← Real.rpow_mul hLp.le]
      simp only [Real.rpow_add hLp]
      ring
    _ ≤ (Cp*D)*x*L^(-A) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 hexp) (by positivity)

end CofClassErrorFinal984
