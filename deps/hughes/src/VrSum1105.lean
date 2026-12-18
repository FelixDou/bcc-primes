import VrSumFinite1105

namespace VrSum1105

open Finset Cof2Plan Dirty EngineEnd VrSumFinite1105

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem affine_range (x : ℝ) (fa : ℕ) (ν : ℤ) (hx : 1 ≤ x)
    (hfa : 1 ≤ fa) (hν : |(ν : ℝ)| + 1 ≤ x)
    (n : ℕ) (hn : n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊) :
    1 ≤ ((fa : ℤ) * (n : ℤ) + ν).toNat ∧
    ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) ≤ (2 * (fa : ℝ) + 1) * x ∧
    ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) = (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by
  have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have hn2 : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * x)).mp (mem_Ioc.mp hn).2
  have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
  have hmul : (n : ℝ) ≤ (fa : ℝ) * (n : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg n) hfaR
  have hpos : (1 : ℝ) ≤ (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by
    have hv := neg_abs_le (ν : ℝ)
    linarith
  have hposZ : (0 : ℤ) ≤ (fa : ℤ) * (n : ℤ) + ν := by exact_mod_cast (show (0 : ℝ) ≤ (fa : ℝ) * (n : ℝ) + (ν : ℝ) by linarith)
  have hcastZ : (((fa : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (fa : ℤ) * (n : ℤ) + ν := Int.toNat_of_nonneg hposZ
  have hcast : ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) = (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by exact_mod_cast hcastZ
  refine ⟨?_, ?_, hcast⟩
  · exact_mod_cast (hcast ▸ hpos)
  · rw [hcast]
    have hv := le_abs_self (ν : ℝ)
    have hmul2 := mul_le_mul_of_nonneg_left hn2 (Nat.cast_nonneg fa : (0 : ℝ) ≤ (fa : ℝ))
    nlinarith

theorem power_count (L A B w : ℝ) (hL : 1 ≤ L) (hA : 0 < A) (hB : A + 2 ≤ B)
    (hw : L ^ (2 * B) ≤ w) :
    L * (L ^ (-A - 2 * B - 1) * (L ^ B) ^ 2 +
      (L ^ (-A - B - 2) + 1 / w) * (L ^ B * (1 + Real.log (L ^ B)))) ≤
        (3 + 2 * B) * L ^ (-A) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hB0 : 0 ≤ B := by linarith
  have hR1 : 1 ≤ L ^ B := Real.one_le_rpow hL hB0
  have hlog0 : 0 ≤ Real.log (L ^ B) := Real.log_nonneg hR1
  have hlog : 1 + Real.log (L ^ B) ≤ (1 + B) * L := by
    rw [Real.log_rpow hLp]
    have hl := Real.log_le_sub_one_of_pos hLp
    nlinarith [mul_le_mul_of_nonneg_left (le_trans hl (by linarith : L - 1 ≤ L)) hB0]
  have hwi : 1 / w ≤ L ^ (-2 * B) := by
    calc
      _ ≤ 1 / L ^ (2 * B) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLp _) hw
      _ = L ^ (-2 * B) := by rw [show -2 * B = -(2 * B) by ring, Real.rpow_neg hLp.le]; simp [one_div]
  have h0 : L * L ^ (-A - 2 * B - 1) * (L ^ B) ^ 2 = L ^ (-A) := by
    conv_rhs => rw [show -A = 1 + (-A - 2 * B - 1) + B * 2 by ring]
    rw [Real.rpow_add hLp, Real.rpow_add hLp, Real.rpow_mul hLp.le]
    norm_num
  have h1 : L * L ^ (-A - B - 2) * L ^ B * L = L ^ (-A) := by
    conv_rhs => rw [show -A = 1 + (-A - B - 2) + B + 1 by ring]
    simp only [Real.rpow_add hLp, Real.rpow_one]
  have h2 : L * L ^ (-2 * B) * L ^ B * L = L ^ (2 - B) := by
    conv_rhs => rw [show 2 - B = 1 + (-2 * B) + B + 1 by ring]
    simp only [Real.rpow_add hLp, Real.rpow_one]
  have htail : L ^ (2 - B) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    _ ≤ L * (L ^ (-A - 2 * B - 1) * (L ^ B) ^ 2 +
        (L ^ (-A - B - 2) + L ^ (-2 * B)) * (L ^ B * ((1 + B) * L))) := by
      gcongr
    _ = (L * L ^ (-A - 2 * B - 1) * (L ^ B) ^ 2) +
        (1 + B) * (L * L ^ (-A - B - 2) * L ^ B * L) +
        (1 + B) * (L * L ^ (-2 * B) * L ^ B * L) := by ring
    _ = L ^ (-A) + (1 + B) * L ^ (-A) + (1 + B) * L ^ (2 - B) := by rw [h0, h1, h2]
    _ ≤ L ^ (-A) + (1 + B) * L ^ (-A) + (1 + B) * L ^ (-A) := by gcongr
    _ = (3 + 2 * B) * L ^ (-A) := by ring

theorem vrSum (hmoment : Cof2VrB.FbMoment) (hcount : Cof2VrB.CondCount) : Cof2Vr.VrSum := by
  classical
  intro hV c θ A fa K0 B hc hA hfa hB Cflat hCflat ν hν
  obtain ⟨CF, xF, hCF, hmoment⟩ := hmoment hV c θ K0 hc Cflat hCflat
  refine ⟨2 * CF * (2 * (fa : ℝ) + 1) * (3 + 2 * B),
    max xF (max (Real.exp 2) (|(ν : ℝ)| + 1)), ?_, ?_⟩
  · have hB0 : 0 ≤ B := by linarith
    positivity
  · intro x hx X hX ξ γ w hband hξ hγ hw lam W W' K hlam hK hpt
    have hxF : xF ≤ x := (le_max_left _ _).trans hx
    have hxexp : Real.exp 2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hxν : |(ν : ℝ)| + 1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hxexp
    have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hL2 : 2 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 2) hxexp
    have hL1 : 1 ≤ Real.log x := by linarith
    have hLp : 0 < Real.log x := by linarith
    have hB0 : 0 ≤ B := by linarith
    have hR : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB0
    have hw2 : 2 ≤ w := by
      apply le_trans ?_ hw
      apply le_trans hL2
      simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ 2 * B by linarith)
    have hwpos : 0 < w := by linarith
    let Y : ℝ := (2 * (fa : ℝ) + 1) * x
    have hY : 1 ≤ Y := by dsimp [Y]; nlinarith [show (0 : ℝ) ≤ (fa : ℝ) from Nat.cast_nonneg fa]
    have hm := hmoment x hxF X hX ξ γ hband hξ hγ Y w hY hw2
    let s := (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν))
    let N : ℕ → ℕ := fun n => ((fa : ℤ) * (n : ℤ) + ν).toNat
    have hN : ∀ n ∈ s, 1 ≤ N n ∧ (N n : ℝ) ≤ Y ∧
        (N n : ℝ) = (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by
      intro n hn
      exact affine_range x fa ν hx1 hfa hxν n (mem_filter.mp hn).1
    have hNinj : Set.InjOn N s := by
      intro n hn m hm heq
      have hcast : (N n : ℝ) = (N m : ℝ) := by exact_mod_cast heq
      have hprod : (fa : ℝ) * (n : ℝ) = (fa : ℝ) * (m : ℝ) := by
        rw [(hN n hn).2.2, (hN m hm).2.2] at hcast
        linarith
      have hfa0 : (fa : ℝ) ≠ 0 := by
        have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
        linarith
      exact_mod_cast mul_left_cancel₀ hfa0 hprod
    have hsum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) : ∑ n ∈ s, f (N n) ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, f n := by
      apply sum_le_sum_of_injOn N hNinj
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        exact mem_Icc.mpr ⟨(hN n hn).1, (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ Y)).mpr (hN n hn).2.1⟩
      · intro n hn
        exact le_rfl
      · intro n hn hnot
        exact hf n
    have hFg : ∑ n ∈ s, ‖TypeI.Fb X (sig ξ) γ (N n)‖ *
        (∏ p ∈ (N n).primeFactors, (1 + 3 / (p : ℝ))) ≤ CF * Y := by
      apply le_trans (hsum (fun n => ‖TypeI.Fb X (sig ξ) γ n‖ *
        (∏ p ∈ n.primeFactors, (1 + 3 / (p : ℝ)))) (by intro n; positivity)) hm.1
    have hFgT : ∑ n ∈ s, ‖TypeI.Fb X (sig ξ) γ (N n)‖ *
        (∏ p ∈ (N n).primeFactors, (1 + 3 / (p : ℝ))) *
        (∑ p ∈ (N n).primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) ≤ CF * Y / w := by
      apply le_trans (hsum (fun n => ‖TypeI.Fb X (sig ξ) γ n‖ *
        (∏ p ∈ n.primeFactors, (1 + 3 / (p : ℝ))) *
        (∑ p ∈ n.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)))
        (by intro n; positivity)) hm.2
    have hLam : ∀ n ∈ s, |lam n| ≤ 2 * Real.log x := by
      intro n hn
      obtain hlam | hlam := hlam
      · subst lam
        norm_num
        linarith
      · subst lam
        have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
        have hn2 : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * x)).mp
          (mem_Ioc.mp (mem_filter.mp hn).1).2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
        rw [abs_of_nonneg (Real.log_nonneg hn1)]
        have hl := Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ)) hn2
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxp.ne'] at hl
        have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
    have hpoint : ∀ j ∈ range ⌊Real.log x ^ B⌋₊, ∀ n ∈ s,
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (N n) -
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W' y : ℝ) : ℂ)) (j + 1) (N n)‖ ≤
          K * (Real.log x ^ (-A - 2 * B - 1) +
            (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) *
              (∏ p ∈ (N n).primeFactors, (1 + 3 / (p : ℝ))) *
              (Real.log x ^ (-A - B - 2) +
                ∑ p ∈ (N n).primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ))) := by
      intro j hj n hn
      apply hpt (j + 1) (by omega)
      · exact (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ Real.log x ^ B)).mp
          (Nat.succ_le_of_lt (mem_range.mp hj))
      · exact (hN n hn).1
      · exact (hN n hn).2.1
    have hb := finite_mt_bound hcount X ξ γ fa ν x (Real.log x ^ B) w (2 * Real.log x) K
      (Real.log x ^ (-A - 2 * B - 1)) (Real.log x ^ (-A - B - 2)) (CF * Y) lam W W'
      hR hwpos (by positivity) hK (by positivity) (by positivity) (by positivity) hLam hFg hFgT hpoint
    calc
      _ ≤ 2 * Real.log x * K * (CF * Y) *
          (Real.log x ^ (-A - 2 * B - 1) * (Real.log x ^ B) ^ 2 +
            (Real.log x ^ (-A - B - 2) + 1 / w) * (Real.log x ^ B * (1 + Real.log (Real.log x ^ B)))) := hb
      _ = (2 * CF * (2 * (fa : ℝ) + 1) * K * x) *
          (Real.log x * (Real.log x ^ (-A - 2 * B - 1) * (Real.log x ^ B) ^ 2 +
            (Real.log x ^ (-A - B - 2) + 1 / w) * (Real.log x ^ B * (1 + Real.log (Real.log x ^ B))))) := by
        dsimp [Y]
        ring
      _ ≤ (2 * CF * (2 * (fa : ℝ) + 1) * K * x) * ((3 + 2 * B) * Real.log x ^ (-A)) := by
        exact mul_le_mul_of_nonneg_left
          (power_count (Real.log x) A B w hL1 hA (by linarith) hw) (by positivity)
      _ = _ := by ring


end VrSum1105
