import CofTIISum

namespace Grid991

open Dirty EngineEnd ArcsAL Finset CofTII

theorem dyadicUnique : DyadicUnique := by
  intro U y hU hUy
  have hex : ∃ i : ℕ, y ≤ 2 * (U * (2:ℝ)^i) := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (y / U) (by norm_num : (1:ℝ) < 2)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hU] at hN
    have := pow_pos (by norm_num : (0:ℝ) < 2) N
    nlinarith
  classical
  refine ⟨Nat.find hex, ⟨?_, Nat.find_spec hex⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simpa using hUy
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hmin
      have h2 : (2:ℝ) ^ (Nat.find hex) = 2 * 2 ^ (Nat.find hex - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h2]; linarith
  · intro j hj
    obtain ⟨hj1, hj2⟩ := hj
    have hij : Nat.find hex ≤ j := Nat.find_min' hex hj2
    by_contra hne
    have hlt : Nat.find hex < j := lt_of_le_of_ne hij (Ne.symm hne)
    have hp : (2:ℝ) ^ (Nat.find hex + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hlt
    have hspec := Nat.find_spec hex
    rw [pow_succ] at hp
    nlinarith

theorem gridFacts : GridFacts := by
  intro x fa hxe hfa
  have he1 : (1:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0); linarith
  have hx1 : 1 < x := lt_of_lt_of_le he1 hxe
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hfa' : (1:ℝ) ≤ fa := by exact_mod_cast hfa
  have hfapos : (0:ℝ) < fa := by linarith
  set U := x ^ (1/5:ℝ) with hUdef
  have hU : 0 < U := Real.rpow_pos_of_pos hxpos _
  have hU2 : 0 < U ^ 2 := pow_pos hU 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogfa : 0 ≤ Real.log (2 * (fa:ℝ)) := Real.log_nonneg (by linarith)
  have hlogU : Real.log U = (1/5) * Real.log x := Real.log_rpow hxpos _
  have h2fa : (0:ℝ) < 2 * (fa:ℝ) := by linarith
  have hA : Real.log (2 * (fa:ℝ) * x / U ^ 2) = Real.log (2 * (fa:ℝ)) + (3/5) * Real.log x := by
    rw [Real.log_div (mul_pos h2fa hxpos).ne' hU2.ne', Real.log_mul h2fa.ne' hxpos.ne',
      Real.log_pow, hlogU]; push_cast; ring
  set s := Real.log (2 * (fa:ℝ) * x / U ^ 2) / Real.log 2 with hsdef
  have hs0 : 0 ≤ s := by
    rw [hsdef, hA]; apply div_nonneg _ hlog2.le; nlinarith
  have hgq : gq x fa = ⌈s⌉₊ + 1 := rfl
  have hApos : 0 < 2 * (fa:ℝ) * x / U ^ 2 := div_pos (mul_pos h2fa hxpos) hU2
  have h2s : (2:ℝ) ^ s = 2 * (fa:ℝ) * x / U ^ 2 := by
    rw [Real.rpow_def_of_pos (by norm_num), hsdef, mul_div_cancel₀ _ hlog2.ne', Real.exp_log hApos]
  have hgq_gt : 2 * (fa:ℝ) * x / U ^ 2 < (2:ℝ) ^ (gq x fa) := by
    rw [← h2s, ← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    rw [hgq]; push_cast
    have := Nat.le_ceil s; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hc : (gR x fa).card ≤ gq x fa * gq x fa := by
      unfold gR
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_range]
    have hq : ((gq x fa : ℕ) : ℝ) ≤ Hfa fa * Real.log x := by
      rw [hgq]; push_cast
      have hc1 : (⌈s⌉₊ : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0
      have key : s + 2 ≤ Hfa fa * Real.log x := by
        rw [hsdef, hA]; unfold Hfa
        have e : ((Real.log (2 * (fa:ℝ)) + 3/5) / Real.log 2 + 2) * Real.log x -
            ((Real.log (2 * (fa:ℝ)) + 3/5 * Real.log x) / Real.log 2 + 2) =
            Real.log (2 * (fa:ℝ)) * (Real.log x - 1) / Real.log 2 + 2 * (Real.log x - 1) := by
          field_simp; ring
        have h1 : 0 ≤ Real.log (2 * (fa:ℝ)) * (Real.log x - 1) / Real.log 2 :=
          div_nonneg (mul_nonneg hlogfa (by linarith)) hlog2.le
        linarith
      linarith
    have hq0 : (0:ℝ) ≤ (gq x fa : ℝ) := Nat.cast_nonneg _
    calc ((gR x fa).card : ℝ) ≤ ((gq x fa * gq x fa : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (gq x fa : ℝ) * (gq x fa : ℝ) := by push_cast; ring
      _ ≤ (Hfa fa * Real.log x) * (Hfa fa * Real.log x) := mul_le_mul hq hq hq0 (hq0.trans hq)
      _ = Hfa fa ^ 2 * Real.log x ^ 2 := by ring
  · intro ij hij
    unfold gR at hij
    rw [Finset.mem_filter] at hij
    have h6 : x ^ (1/6:ℝ) ≤ U := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    have hM : ∀ i : ℕ, x ^ (1/6:ℝ) ≤ gM x i := by
      intro i; unfold gM; rw [← hUdef]
      have : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    refine ⟨hM _, hM _, ?_⟩
    have := hij.2.2; linarith [this]
  · intro m k hm hk hT1 hT2
    obtain ⟨i, ⟨hi1, hi2⟩, hiu⟩ := dyadicUnique U m hU hm
    obtain ⟨j, ⟨hj1, hj2⟩, hju⟩ := dyadicUnique U k hU hk
    have hmpos : 0 < m := hU.trans hm
    have hkpos : 0 < k := hU.trans hk
    have hbig : ∀ (i : ℕ) (y : ℝ), U * 2 ^ i < y → y * U < 2 * ((fa:ℝ) * x) → i < gq x fa := by
      intro i y hy hyU
      by_contra hge
      push Not at hge
      have h2 : (2:ℝ) ^ (gq x fa) ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hge
      have h3 := (div_lt_iff₀ hU2).mp hgq_gt
      have h4 : (2:ℝ) ^ (gq x fa) * U ^ 2 ≤ 2 ^ i * U ^ 2 := mul_le_mul_of_nonneg_right h2 hU2.le
      have h5 := mul_lt_mul_of_pos_right hy hU
      nlinarith
    have hmU : m * U < 2 * ((fa:ℝ) * x) := by
      have := mul_lt_mul_of_pos_left hk hmpos; linarith
    have hkU : k * U < 2 * ((fa:ℝ) * x) := by
      have := mul_lt_mul_of_pos_left hm hkpos; linarith
    have hi : i < gq x fa := hbig i m hi1 hmU
    have hj : j < gq x fa := hbig j k hj1 hkU
    have hMi : 0 < U * 2 ^ i := by positivity
    have hMj : 0 < U * 2 ^ j := by positivity
    refine ⟨(i, j), ⟨?_, hi1, hi2, hj1, hj2⟩, ?_⟩
    · unfold gR
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨hi, hj⟩, ?_, ?_⟩
      · show (fa:ℝ) * x < 4 * gM x i * gM x j
        unfold gM; rw [← hUdef]
        have := mul_le_mul hi2 hj2 hkpos.le (by positivity : (0:ℝ) ≤ 2 * (U * 2^i))
        nlinarith
      · show gM x i * gM x j < 2 * ((fa:ℝ) * x)
        unfold gM; rw [← hUdef]
        have := mul_lt_mul'' hi1 hj1 hMi.le hMj.le
        linarith
    · rintro ⟨i', j'⟩ ⟨_, h1, h2, h3, h4⟩
      have e1 : i' = i := hiu i' ⟨h1, h2⟩
      have e2 : j' = j := hju j' ⟨h3, h4⟩
      rw [e1, e2]


end Grid991
