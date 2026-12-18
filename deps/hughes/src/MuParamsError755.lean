import MuParamsBounds755
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics

lemma error_bound (A C1 C C0 L : ℝ) (hA : 0 < A) (hC1 : 0 ≤ C1)
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hL : 3 ≤ L)
    (hsmall : L^A ≤ Real.exp L)
    (hsig : 3/4 ≤ sig1 1 (Real.exp L))
    (hsig1 : sig1 1 (Real.exp L) < 1)
    (hsave : (Real.exp L)^(sig1 1 (Real.exp L)) ≤
      Real.exp L * L^(-(2*A+C1+1))) :
    err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp (Real.exp L))
      (sig1 1 (Real.exp L)) (max C0 (C * Real.log (Real.exp L)^C1)) (Real.exp L) ≤
      (194 + (16*Real.pi+192)*(C+C0)) * Real.exp L * Real.log (Real.exp L)^(-A) := by
  let X := Real.exp L
  let h := L^(-A)
  let T := L^(2*A+C1+1)
  let a := 1+1/L
  let s := sig1 1 X
  let B := max C0 (C*L^C1)
  let Q := C+C0
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hX0 : 0 < X := Real.exp_pos _
  have hh0 : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hT0 : 0 < T := Real.rpow_pos_of_pos hL0 _
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have ha : 1 < a := by
    have : 0 < 1/L := by positivity
    dsimp [a]; linarith
  have ha2 : a ≤ 2 := by
    have hd : 1/L ≤ 1 := (div_le_iff₀ hL0).2 (by simpa using hL1)
    dsimp [a]; linarith
  have hs : 0 ≤ s := by dsimp [s,X]; linarith
  have has : 0 ≤ a-s := by dsimp [s,X]; linarith
  have has2 : a-s ≤ 2 := by linarith
  have hB0 : 0 ≤ B := le_trans hC0 (le_max_left _ _)
  have hB : B ≤ Q*L^C1 := by
    have hpow := Real.one_le_rpow hL1 hC1
    apply max_le
    · dsimp [Q]
      nlinarith [Real.rpow_pos_of_pos hL0 C1]
    · dsimp [Q]
      nlinarith [Real.rpow_pos_of_pos hL0 C1]
  have hXa : X^a ≤ 3*X := by
    have heq : X^a = X*Real.exp 1 := by
      dsimp [X,a]
      rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]
      rw [show L*(1+1/L)=L+1 by field_simp]
      exact Real.exp_add _ _
    rw [heq]
    have := Real.exp_one_lt_d9
    nlinarith
  have hM : 1+1/(a-1) ≤ 2*L := by
    have heq : 1/(a-1)=L := by dsimp [a]; field_simp <;> ring
    rw [heq]; linarith
  have hXh : 1 ≤ X*h := by
    dsimp [h]
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)).2 (by dsimp [X]; simpa using hsmall)
  have hhT : h*h*T = L^(C1+1) := by
    dsimp [h,T]
    rw [pow_mul L _ _ hL0, pow_mul L _ _ hL0]
    congr 1; ring
  have hhTl : L ≤ h*h*T := by
    rw [hhT]
    calc
      L = L^(1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L^(C1+1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have et : 32*(1+1/(a-1))*X^a/(h*T) ≤ 192*X*h := by
    apply (div_le_iff₀ (mul_pos hh0 hT0)).2
    calc
      _ ≤ 32*(2*L)*(3*X) := by gcongr
      _ = 192*X*L := by ring
      _ ≤ 192*X*(h*h*T) := mul_le_mul_of_nonneg_left hhTl (by positivity)
      _ = _ := by ring
  have hleftpow : (Q*L^C1)*(X*L^(-(2*A+C1+1)))/h ≤ Q*X*h := by
    have heq : L^C1*L^(-(2*A+C1+1))/h = h/L := by
      dsimp [h]
      rw [pow_mul L _ _ hL0, ← Real.rpow_sub hL0]
      calc
        _ = L^(-A-1) := by congr 1; ring
        _ = L^(-A)/L := by rw [Real.rpow_sub hL0, Real.rpow_one]
    calc
      _ = Q*X*(L^C1*L^(-(2*A+C1+1))/h) := by ring
      _ = Q*X*(h/L) := by rw [heq]
      _ ≤ Q*X*h := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_iff₀ hL0).2 (by nlinarith)
  have el : 16*Real.pi*B*X^s/h ≤ 16*Real.pi*Q*X*h := by
    calc
      _ ≤ 16*Real.pi*(Q*L^C1)*(X*L^(-(2*A+C1+1)))/h := by
        gcongr
      _ = 16*Real.pi*((Q*L^C1)*(X*L^(-(2*A+C1+1)))/h) := by ring
      _ ≤ 16*Real.pi*(Q*X*h) := mul_le_mul_of_nonneg_left hleftpow (by positivity)
      _ = _ := by ring
  have hden : L^C1 ≤ h*h*T^2 := by
    have heq : h*h*T^2 = L^(2*A+2*C1+2) := by
      dsimp [h,T]
      rw [← Real.rpow_natCast T 2]
      dsimp [T]
      rw [← Real.rpow_mul hL0.le, pow_mul L _ _ hL0, pow_mul L _ _ hL0]
      congr 1; ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have eh : 32*(a-s)*B*X^a/(h*(1+T^2)) ≤ 192*Q*X*h := by
    apply (div_le_iff₀ (by positivity : 0<h*(1+T^2))).2
    calc
      _ ≤ 32*2*(Q*L^C1)*(3*X) := by gcongr
      _ = 192*Q*X*L^C1 := by ring
      _ ≤ 192*Q*X*(h*h*T^2) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ 192*Q*X*(h*h*(1+T^2)) := by gcongr; nlinarith
      _ = _ := by ring
  have hc : 0 ≤ 1/(2*Real.pi) := by positivity
  have hc1 : 1/(2*Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).2
    have := Real.pi_gt_three; linarith
  have es : h*X+1 ≤ 2*X*h := by linarith
  simp only [err, hp, Tp, alp, Real.log_exp]
  change (h*X+1)+32*(1+1/(a-1))*X^a/(h*T)+
    1/(2*Real.pi)*(16*Real.pi*B*X^s/h+32*(a-s)*B*X^a/(h*(1+T^2))) ≤
      (194+(16*Real.pi+192)*Q)*X*h
  calc
    _ ≤ 2*X*h + 192*X*h + 1/(2*Real.pi)*(16*Real.pi*Q*X*h+192*Q*X*h) := by gcongr
    _ ≤ 2*X*h + 192*X*h + 1*(16*Real.pi*Q*X*h+192*Q*X*h) := by gcongr
    _ = _ := by ring
end MuParams755
