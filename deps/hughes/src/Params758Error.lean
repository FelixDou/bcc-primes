import Params758Bounds
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics

lemma error_estimate (A C1 C L y s : ℝ) (hA : 0 < A) (hC1 : 0 ≤ C1)
    (hC : 0 ≤ C) (hL : 3 ≤ L) (hyp : 0 < y)
    (hly : 1 ≤ Real.log y) (hlyu : Real.log y ≤ 2*L)
    (hybig : L^A ≤ y) (hs : 3/4 ≤ s) (hs1 : s < 1)
    (hshift : y^s ≤ y*L^(-(2*A+C1))) :
    err (L^(-A)) (L^(2*A+C1+1)) (alp y) s (C*L^C1) y ≤
      (290+(16*Real.pi+192)*C)*y*L^(-A) := by
  let h := L^(-A)
  let T := L^(2*A+C1+1)
  let a := alp y
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hLp _
  have ht : 0 < T := Real.rpow_pos_of_pos hLp _
  have hlog : 0 < Real.log y := by linarith
  have hya : y^a ≤ 3*y := by
    have heq : y^a = y*Real.exp 1 := by
      dsimp [a, alp]
      rw [Real.rpow_def_of_pos hyp, show Real.log y*(1+1/Real.log y)=Real.log y+1 by field_simp]
      rw [Real.exp_add, Real.exp_log hyp]
    rw [heq]
    have he := Real.exp_one_lt_d9
    nlinarith
  have ha1 : 1 < a := by
    have : 0 < 1/Real.log y := by positivity
    dsimp [a,alp]; linarith
  have ha2 : a ≤ 2 := by
    have : 1/Real.log y ≤ 1 := (div_le_iff₀ hlog).2 (by simpa using hly)
    dsimp [a,alp]; linarith
  have has0 : 0 ≤ a-s := by linarith
  have has2 : a-s ≤ 2 := by linarith
  have hM : 1+1/(a-1) ≤ 3*L := by
    have heq : 1/(a-1)=Real.log y := by dsimp [a,alp]; field_simp <;> ring
    rw [heq]; linarith
  have hhT : h*h*T = L^(C1+1) := by
    dsimp [h,T]
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    congr 1; ring
  have hden : L ≤ h*h*T := by
    rw [hhT]
    calc
      L = L^(1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L^(C1+1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hbig : 1 ≤ y*h := by
    dsimp [h]
    rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hLp A)).2 (by simpa using hybig)
  have trunc : 32*(1+1/(a-1))*y^a/(h*T) ≤ 288*y*h := by
    apply (div_le_iff₀ (mul_pos hh ht)).2
    calc
      _ ≤ 32*(3*L)*(3*y) := by gcongr
      _ = 288*y*L := by ring
      _ ≤ 288*y*(h*h*T) := by gcongr
      _ = _ := by ring
  have hlcancel : L^C1 * L^(-(2*A+C1)) / h = h := by
    dsimp [h]
    rw [← Real.rpow_add hLp, ← Real.rpow_sub hLp]
    congr 1; ring
  have left : 16*Real.pi*(C*L^C1)*y^s/h ≤ 16*Real.pi*C*y*h := by
    calc
      _ ≤ 16*Real.pi*(C*L^C1)*(y*L^(-(2*A+C1)))/h := by gcongr
      _ = 16*Real.pi*C*y*(L^C1*L^(-(2*A+C1))/h) := by ring
      _ = _ := by rw [hlcancel]
  have hden2 : L^C1 ≤ h*h*(1+T^2) := by
    have heq : h*h*T^2 = L^(2*A+2*C1+2) := by
      dsimp [h,T]
      rw [← Real.rpow_natCast (L^(2*A+C1+1)) 2, ← Real.rpow_mul hLp.le]
      rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
      congr 1; ring
    calc
      _ ≤ L^(2*A+2*C1+2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = h*h*T^2 := heq.symm
      _ ≤ h*h*(1+T^2) := by nlinarith [sq_nonneg h]
  have horiz : 32*(a-s)*(C*L^C1)*y^a/(h*(1+T^2)) ≤ 192*C*y*h := by
    apply (div_le_iff₀ (by positivity : 0<h*(1+T^2))).2
    calc
      _ ≤ 32*2*(C*L^C1)*(3*y) := by gcongr
      _ = 192*C*y*L^C1 := by ring
      _ ≤ 192*C*y*(h*h*(1+T^2)) := by gcongr
      _ = _ := by ring
  have hpi : 0 ≤ 1/(2*Real.pi) := by positivity
  have hpi1 : 1/(2*Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).2
    have := Real.pi_gt_three; linarith
  have hside : 0 ≤ 16*Real.pi*C*y*h+192*C*y*h := by positivity
  change (h*y+1)+32*(1+1/(a-1))*y^a/(h*T)+
    1/(2*Real.pi)*(16*Real.pi*(C*L^C1)*y^s/h+
      32*(a-s)*(C*L^C1)*y^a/(h*(1+T^2))) ≤ (290+(16*Real.pi+192)*C)*y*h
  calc
    _ ≤ 2*y*h+288*y*h+1/(2*Real.pi)*(16*Real.pi*C*y*h+192*C*y*h) := by
      gcongr
      linarith
    _ ≤ 2*y*h+288*y*h+1*(16*Real.pi*C*y*h+192*C*y*h) := by gcongr
    _ = _ := by ring
end ArcsMSParams758
