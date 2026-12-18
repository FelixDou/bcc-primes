import GeometryLog535
namespace GeometryBoundary535
open Reg Count Dirty Engine EngineRoot RootEdge487
open GeometryLog535

lemma absorb_coefficient (a d t b : ℝ) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hb : b ≤ Real.exp (d*t)) : a*b ≤ Real.exp ((Real.log a+d)*t) := by
  have hap : 0 < a := by linarith
  calc a*b ≤ a*Real.exp (d*t) := mul_le_mul_of_nonneg_left hb hap.le
    _ = Real.exp (Real.log a+d*t) := by rw [Real.exp_add,Real.exp_log hap]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh := le_mul_of_one_le_right (Real.log_nonneg ha) ht
      nlinarith

lemma root_bound (F : Fixed) (X : Data) (k : Kern) (L : ℝ)
    (hK : X.K = F.K0) (hL : 1 ≤ L) (hκ : 0 < F.κ) (hθ : 0 < F.θ)
    (hcθ : 0 ≤ F.cθ) (hJ : (X.J:ℝ) ≤ L^F.κ)
    (hm : (X.J:ℝ)+1 ≤ 2*L^F.κ) (hH0 : 0 ≤ H X F.c)
    (hH : H X F.c ≤ alpha*L^F.θ) (hY : 1 ≤ k.Y)
    (hlogY : Real.log k.Y ≤ F.cθ*L^F.θ) :
    rootBound X k F.ν F.c ≤ Real.exp (CN F * L^u F) := by
  let t := L^u F
  let A1 := ((X.J:ℝ)+1)^X.K * k.Y^(1/5:ℝ)
  let M1 := Real.exp ((X.J:ℝ)*H X F.c)*k.Y^(1/5:ℝ)
  let A2 := (2:ℝ)^X.K * ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X F.c)
  let M2 := Real.exp (((X.J:ℝ)+1)*H X F.c)
  let E := Real.exp (max (D1 F) (D2 F)*t)
  have ht : 1 ≤ t := Real.one_le_rpow hL (by unfold u; linarith)
  have hYp : 1 ≤ k.Y^(1/5:ℝ) := Real.one_le_rpow hY (by norm_num)
  have hmpos : (1:ℝ) ≤ (X.J:ℝ)+1 := by
    have hn : (0:ℝ) ≤ X.J := Nat.cast_nonneg _
    linarith
  have hA1 : 1 ≤ A1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hmpos) hYp
  have hM1 : 1 ≤ M1 := one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) hH0)) hYp
  have hM2 : 1 ≤ M2 := Real.one_le_exp_iff.mpr (by positivity)
  have hA20 : 0 ≤ A2 := by dsimp [A2]; positivity
  have hp := multiplier_bounds F X.K X.J L (H X F.c) k.Y hK hL hκ hθ hcθ hJ hm hH0 hH hY hlogY
  have hp1 : A1*M1 ≤ E := hp.1.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have hp2 : A2*M2 ≤ E := hp.2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
  have hA1E : A1 ≤ E := (le_mul_of_one_le_right (by linarith : 0≤A1) hM1).trans hp1
  have hA2E : A2 ≤ E := (le_mul_of_one_le_right hA20 hM2).trans hp2
  have hE : 1 ≤ E := (one_le_mul_of_one_le_of_one_le hA1 hM1).trans hp1
  have hv : 0 ≤ v F := abs_nonneg _
  have hvp1 := mul_le_mul_of_nonneg_left hp1 hv
  have hvp2 := mul_le_mul_of_nonneg_left hp2 hv
  have hrb : rootBound X k F.ν F.c = 2+2*A1*(v F*M1+1)+2*A2*(v F*M2+1) := by
    dsimp [rootBound,A1,M1,A2,M2,v]
    ring
  have hmain : rootBound X k F.ν F.c ≤ (4*v F+6)*E := by
    rw [hrb]
    nlinarith
  exact hmain.trans (by
    simpa only [CN,t,E] using absorb_coefficient (4*v F+6) (max (D1 F) (D2 F)) t E
      (by linarith) ht (le_refl E))

lemma boundary_bound (F : Fixed) (X : Data) (k : Kern) (L T : ℝ)
    (ht : 1 ≤ L^u F) (hT : 1 ≤ T) (hlogT : Real.log T ≤ CT F*L^u F)
    (hr : rootBound X k F.ν F.c ≤ Real.exp (CN F*L^u F)) :
    boundary X k F.ν F.c T ≤ Real.exp (CB F*L^u F) := by
  let E := Real.exp (max (CT F) (CN F)*L^u F)
  have hE0 : 0 ≤ L^u F := by linarith
  have hTE : T ≤ E := ((Real.log_le_iff_le_exp (by linarith : 0<T)).mp hlogT).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0))
  have hRE : rootBound X k F.ν F.c ≤ E := hr.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0))
  have hv : 0 ≤ v F := abs_nonneg _
  have hVE := mul_le_mul_of_nonneg_left hTE hv
  have hmain : boundary X k F.ν F.c T ≤ (10240*(v F+1)+30)*E := by
    change 10240*(v F*T+1)+30*rootBound X k F.ν F.c ≤ _
    nlinarith
  exact hmain.trans (by
    simpa only [CB,E] using absorb_coefficient (10240*(v F+1)+30) (max (CT F) (CN F)) (L^u F) E
      (by linarith) ht (le_refl E))

end GeometryBoundary535
