import TypeIPlan

/-!
LsBody ⟹ TailFirstMoment (n12 ⟹ n30), unit. Fresh namespace.
Conductors above T = f^(1/10) are split into the blocks (T 2^i, 2 T 2^i], i < Nat.log 2 Q + 1.
-/

namespace Audit885T

open Finset TypeI TypeIPlan Dirty

lemma pt_split (c T v : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    (if T < c then v else 0) =
      ∑ i ∈ range n, (if T * 2 ^ i < c ∧ c ≤ 2 * (T * 2 ^ i) then v else 0) +
        (if T * 2 ^ n < c then v else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, add_assoc]
    congr 1
    have e : T * 2 ^ (n + 1) = 2 * (T * 2 ^ n) := by ring
    have hp : 0 ≤ T * 2 ^ n := mul_nonneg hT (by positivity)
    rw [e]
    by_cases h1 : T * 2 ^ n < c
    · by_cases h2 : c ≤ 2 * (T * 2 ^ n)
      · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (by linarith)]
        ring
      · rw [if_pos h1, if_neg (fun h => h2 h.2), if_pos (by linarith)]
        ring
    · rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg (by linarith)]
      ring

lemma split_sum {q : ℕ} (hq : 1 ≤ q) (g : DirichletCharacter ℂ q → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (hn : (q : ℝ) < T * 2 ^ n) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => T < (χ.conductor : ℝ)), g χ =
      ∑ i ∈ range n, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => T * 2 ^ i < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * (T * 2 ^ i)), g χ := by
  rw [sum_filter]
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  have hc : χ.conductor ≤ q := Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level χ)
  have hc' : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hc
  rw [pt_split (χ.conductor : ℝ) T (g χ) hT n, if_neg (by linarith), add_zero]

theorem tailFirstMoment_of_lsBody (h : TypeI.LsBody) : TypeIPlan.TailFirstMoment := by
  intro K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨CL, xL, hL⟩ := h K0 θ cA hK0 hθ0 hθ1 hcA
  refine ⟨5 * max CL 1, max xL 3, by positivity, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro x hx X hX f ξ γ lo hi hB hξ hγ hlo hhi
  have hxL : xL ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hf1 : (1 : ℝ) ≤ f := hB.1
  have hf0 : (0 : ℝ) < f := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log x with hLdef
  set Q := ⌊x ^ (9 / 20 : ℝ)⌋₊ with hQ
  set T := f ^ (1 / 10 : ℝ) with hTdef
  have hT1 : (1 : ℝ) ≤ T := Real.one_le_rpow hf1 (by norm_num)
  have hT0 : (0 : ℝ) < T := by linarith
  set I := Nat.log 2 Q + 1 with hI
  have hQI : (Q : ℝ) < T * 2 ^ I := by
    have h1 : Q < 2 ^ I := Nat.lt_pow_succ_log_self (by norm_num) Q
    have h2 : (Q : ℝ) < (2 : ℝ) ^ I := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ I ≤ T * 2 ^ I := le_mul_of_one_le_left (by positivity) hT1
    linarith
  -- the block bound from LsBody
  have hblock : ∀ i : ℕ,
      ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => T * 2 ^ i < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * (T * 2 ^ i)),
          ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ ≤
        max CL 1 * x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) := by
    intro i
    have hR : (1 : ℝ) ≤ T * 2 ^ i := le_trans hT1 (le_mul_of_one_le_right hT0.le (one_le_pow₀ (by norm_num)))
    have := hL x hxL X hX f (T * 2 ^ i) ξ γ lo hi hB hR hξ hγ hlo hhi
    refine le_trans this ?_
    have hnn : 0 ≤ x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) := by
      have : 0 ≤ L ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
      have : 0 ≤ f ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hf0.le _
      have : 0 ≤ (T * 2 ^ i)⁻¹ := by positivity
      positivity
    have e1 : CL * x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) =
        CL * (x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ)))) := by ring
    have e2 : max CL 1 * x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) =
        max CL 1 * (x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ)))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  -- split the conductor range
  have hsplit :
      ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => T < (χ.conductor : ℝ)),
          ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ =
      ∑ i ∈ range I, ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => T * 2 ^ i < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * (T * 2 ^ i)),
          ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have hjQ : ((j + 1 : ℕ) : ℝ) < T * 2 ^ I := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hj
      linarith
    rw [split_sum (q := j + 1) (by omega) _ T hT0.le I hjQ, mul_sum]
  -- numeric bounds
  have hfT : f ^ (-(1 / 2 : ℝ)) ≤ T⁻¹ := by
    rw [hTdef, ← Real.rpow_neg hf0.le]
    exact Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num)
  have hgeo : ∑ i ∈ range I, (T * 2 ^ i)⁻¹ ≤ 2 * T⁻¹ := by
    have : ∑ i ∈ range I, (T * 2 ^ i)⁻¹ = T⁻¹ * ∑ i ∈ range I, (1 / (2 : ℝ)) ^ i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_inv, one_div, inv_pow]
    rw [this]
    have h2 := sum_geometric_two_le I
    have : 0 ≤ T⁻¹ := by positivity
    nlinarith
  have hIL : (I : ℝ) ≤ 3 * L := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hk : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ L := by
      by_cases hQ0 : Q = 0
      · rw [hQ0]; simp; linarith
      · have hpow : 2 ^ Nat.log 2 Q ≤ Q := Nat.pow_log_le_self 2 hQ0
        have hpow' : ((2 : ℝ) ^ Nat.log 2 Q) ≤ (Q : ℝ) := by exact_mod_cast hpow
        have hQx : (Q : ℝ) ≤ x := by
          have a1 : (Q : ℝ) ≤ x ^ (9 / 20 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
          have a2 : x ^ (9 / 20 : ℝ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rw [Real.rpow_one] at a2
          linarith
        have := Real.log_le_log (by positivity) (le_trans hpow' hQx)
        rw [Real.log_pow] at this
        linarith
    have : (Nat.log 2 Q : ℝ) ≤ 2 * L := by nlinarith
    rw [hI]; push_cast; linarith
  -- assemble
  rw [hsplit]
  have hsum := sum_le_sum (fun i (_ : i ∈ range I) => hblock i)
  refine le_trans hsum ?_
  have hL3 : 0 ≤ L ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hM : 0 ≤ max CL 1 * x * L ^ (3 : ℝ) := by
    have : 0 ≤ max CL 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hTinv : 0 ≤ T⁻¹ := by positivity
  have hbr : ∑ i ∈ range I, (T * 2 ^ i)⁻¹ + (I : ℝ) * f ^ (-(1 / 2 : ℝ)) ≤ 5 * L * T⁻¹ := by
    have : (I : ℝ) * f ^ (-(1 / 2 : ℝ)) ≤ 3 * L * T⁻¹ := by
      have hI0 : (0 : ℝ) ≤ I := by positivity
      calc (I : ℝ) * f ^ (-(1 / 2 : ℝ)) ≤ (I : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_left hfT hI0
        _ ≤ 3 * L * T⁻¹ := mul_le_mul_of_nonneg_right hIL hTinv
    nlinarith
  have hfinal : f ^ (-(1 / 10 : ℝ)) = T⁻¹ := by rw [hTdef, Real.rpow_neg hf0.le]
  have h4 : L ^ (4 : ℝ) = L ^ (3 : ℝ) * L := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  rw [hfinal, h4]
  calc max CL 1 * x * L ^ (3 : ℝ) *
        (∑ i ∈ range I, (T * 2 ^ i)⁻¹ + (I : ℝ) * f ^ (-(1 / 2 : ℝ)))
      ≤ max CL 1 * x * L ^ (3 : ℝ) * (5 * L * T⁻¹) := mul_le_mul_of_nonneg_left hbr hM
    _ = 5 * max CL 1 * x * (L ^ (3 : ℝ) * L) * T⁻¹ := by ring

end Audit885T
