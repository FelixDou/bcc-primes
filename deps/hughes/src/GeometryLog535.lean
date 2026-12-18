import RootEdgeGeometryEnvelopes487
namespace GeometryLog535
open Reg Count Dirty Engine EngineRoot RootEdge487

lemma log_overhead (L u : ℝ) (hL : 0 < L) (hu : 0 < u) :
    Real.log L ≤ L^u / (Real.exp 1 * u) := by
  have hp := Real.rpow_pos_of_pos hL u
  have he := Real.exp_pos (1:ℝ)
  have hh := Real.log_le_sub_one_of_pos (div_pos hp he)
  rw [Real.log_div hp.ne' he.ne', Real.log_rpow hL, Real.log_exp] at hh
  apply (le_div_iff₀ (mul_pos he hu)).mpr
  have hb : u * Real.log L ≤ L^u / Real.exp 1 := by linarith
  have hc := (le_div_iff₀ he).mp hb
  nlinarith

lemma log_m_cap (F : Fixed) (K J : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hκ : 0 < F.κ) (hθ : 0 < F.θ) (hm : (J:ℝ)+1 ≤ 2 * L^F.κ) :
    (K:ℝ) * Real.log ((J:ℝ)+1) ≤
      ((K:ℝ)*Real.log 2 + (K:ℝ)*F.κ/(Real.exp 1*u F)) * L^u F := by
  have hLp : 0 < L := by linarith
  have hu : 0 < u F := by unfold u; linarith
  have ht : 1 ≤ L^u F := Real.one_le_rpow hL hu.le
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlm : Real.log ((J:ℝ)+1) ≤ Real.log 2 + F.κ*Real.log L := by
    calc Real.log ((J:ℝ)+1) ≤ Real.log (2*L^F.κ) := Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hLp _).ne',Real.log_rpow hLp]
  calc (K:ℝ)*Real.log ((J:ℝ)+1) ≤ (K:ℝ)*(Real.log 2 + F.κ*Real.log L) :=
      mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg _)
    _ ≤ (K:ℝ)*(Real.log 2 * L^u F + F.κ*(L^u F/(Real.exp 1*u F))) := by
      gcongr
      · exact le_mul_of_one_le_right h2 ht
      · exact log_overhead L (u F) hLp hu
    _ = _ := by ring

lemma power_H (F : Fixed) (J n : ℕ) (L H : ℝ) (hL : 1 ≤ L) (hκ : 0 ≤ F.κ)
    (hJ : (J:ℝ) ≤ L^F.κ) (hH0 : 0 ≤ H) (hH : H ≤ alpha*L^F.θ) :
    ((J:ℝ)+n)*H ≤ ((n:ℝ)+1)*alpha*L^u F := by
  have hLK : 1 ≤ L^F.κ := Real.one_le_rpow hL hκ
  have hpow : L^F.κ * L^F.θ = L^u F := by
    rw [← Real.rpow_add (by linarith : 0<L)]
    congr 1
    unfold u
    ring
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  calc ((J:ℝ)+n)*H ≤ (((n:ℝ)+1)*L^F.κ)*(alpha*L^F.θ) :=
      mul_le_mul (by nlinarith [hn]) hH hH0 (by positivity)
    _ = _ := by rw [← hpow]; ring

lemma multiplier_bounds (F : Fixed) (K J : ℕ) (L H Y : ℝ)
    (hK : K = F.K0) (hL : 1 ≤ L) (hκ : 0 < F.κ) (hθ : 0 < F.θ)
    (hcθ : 0 ≤ F.cθ) (hJ : (J:ℝ) ≤ L^F.κ)
    (hm : (J:ℝ)+1 ≤ 2*L^F.κ) (hH0 : 0 ≤ H) (hH : H ≤ alpha*L^F.θ)
    (hY : 1 ≤ Y) (hlogY : Real.log Y ≤ F.cθ*L^F.θ) :
    (((J:ℝ)+1)^K * Y^(1/5:ℝ)) * (Real.exp ((J:ℝ)*H)*Y^(1/5:ℝ)) ≤
        Real.exp (D1 F * L^u F) ∧
    (2^K * ((J:ℝ)+1)^(2*K) * Real.exp (2*H)) * Real.exp (((J:ℝ)+1)*H) ≤
        Real.exp (D2 F * L^u F) := by
  have hLp : 0 < L := by linarith
  have hYp : 0 < Y := by linarith
  have hmp : 0 < (J:ℝ)+1 := by positivity
  have ht : 1 ≤ L^u F := Real.one_le_rpow hL (by unfold u; linarith)
  have hmLog := log_m_cap F K J L hL hκ hθ hm
  have hJH : (J:ℝ)*H ≤ alpha*L^u F := by
    have hh := power_H F J 0 L H hL hκ.le hJ hH0 hH
    simpa using hh
  have hJ3H : ((J:ℝ)+3)*H ≤ 4*alpha*L^u F := by
    have hh := power_H F J 3 L H hL hκ.le hJ hH0 hH
    norm_num at hh
    exact hh
  have hθu : L^F.θ ≤ L^u F := Real.rpow_le_rpow_of_exponent_le hL (by unfold u; linarith)
  have hlogYu : Real.log Y ≤ F.cθ*L^u F := hlogY.trans (mul_le_mul_of_nonneg_left hθu hcθ)
  constructor
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (pow_pos hmp K).ne' (Real.rpow_pos_of_pos hYp _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hYp _).ne',
      Real.log_pow, Real.log_exp, Real.log_rpow hYp]
    have hsum := add_le_add (add_le_add hmLog hJH)
      (mul_le_mul_of_nonneg_left hlogYu (by norm_num : (0:ℝ)≤2/5))
    rw [hK] at hsum
    unfold D1
    rw [hK]
    nlinarith
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_pos hmp _).ne',
      Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
    have hconst : (K:ℝ)*Real.log 2 ≤ (K:ℝ)*Real.log 2 * L^u F :=
      le_mul_of_one_le_right (by positivity) ht
    have hsum := add_le_add (add_le_add hconst (mul_le_mul_of_nonneg_left hmLog (by norm_num : (0:ℝ)≤2))) hJ3H
    rw [hK] at hsum
    push_cast
    unfold D2
    rw [hK]
    simp only [div_eq_mul_inv] at hsum ⊢
    nlinarith only [hsum]

end GeometryLog535
