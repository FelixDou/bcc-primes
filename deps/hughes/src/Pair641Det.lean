import Pair641Raw

namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

lemma raw_cross (ν : ℤ) (a b : ℕ) (m kk r s : ℤ)
    (h : rawQ ν a b m kk r s) :
    (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b) := by
  obtain ⟨h, _hp, hm, hr⟩ := h
  have hc : (b : ℤ) * (m * kk + ν) = (a : ℤ) * (r * s + ν) := by
    rw [hm, hr]
    ring
  linear_combination hc

lemma raw_iff_cross (ν : ℤ) (a b : ℕ) (m kk r s : ℤ)
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : 0 < m * kk + ν) :
    rawQ ν a b m kk r s ↔
      (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b) := by
  constructor
  · exact raw_cross ν a b m kk r s
  · intro hx
    have hc : (b : ℤ) * (m * kk + ν) = (a : ℤ) * (r * s + ν) := by
      linear_combination hx
    have hd : (a : ℤ) ∣ (b : ℤ) * (m * kk + ν) := ⟨r * s + ν, hc⟩
    have hg : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
      simpa only [Int.gcd_natCast_natCast] using hab
    obtain ⟨h, hm⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
    have haZ : 0 < (a : ℤ) := by exact_mod_cast ha
    have hh : 0 < h := by
      by_contra hn
      have hn' : h ≤ 0 := le_of_not_gt hn
      have hnp := mul_nonpos_of_nonneg_of_nonpos haZ.le hn'
      omega
    refine ⟨h, hh, hm, ?_⟩
    apply mul_left_cancel₀ (ne_of_gt haZ)
    calc
      (a : ℤ) * (r * s + ν) = (b : ℤ) * (m * kk + ν) := hc.symm
      _ = (a : ℤ) * ((b : ℤ) * h) := by rw [hm]; ring

lemma supported_positive (ν : ℤ) (M N : ℝ) (m kk : ℤ)
    (hM : 0 < M) (hN : 0 < N) (hν : |(ν : ℝ)| < M * N)
    (hm : M ≤ (m : ℝ)) (hk : N ≤ (kk : ℝ)) :
    0 < m * kk + ν := by
  have hprod : M * N ≤ (m : ℝ) * (kk : ℝ) :=
    mul_le_mul hm hk hN.le (hM.le.trans hm)
  have habs : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
  have hreal : (0 : ℝ) < (m : ℝ) * (kk : ℝ) + (ν : ℝ) := by linarith
  exact_mod_cast hreal


lemma weighted_det_le_raw (M N Y : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (a b : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 1 ≤ Y)
    (ha : Y ≤ (a:ℝ)) (hνX : |(ν:ℝ)| < M*N)
    (hsα : ∀ m, α m ≠ 0 → M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M)
    (hsβ : ∀ s, β s ≠ 0 → N ≤ (s:ℝ) ∧ (s:ℝ) ≤ 2*N) (q : PairPos) :
    wt α β q * (if Det ν a b q then 1 else 0) ≤
      wt α β q * (if Raw ν a b q then 1 else 0) := by
  by_cases hw : wt α β q = 0
  · simp [hw]
  by_cases hd : Det ν a b q
  · have ham : α (q.1.1:ℤ) ≠ 0 := by intro h; simp [wt,h] at hw
    have hbk : β (q.1.2:ℤ) ≠ 0 := by intro h; simp [wt,h] at hw
    have hp := supported_positive ν M N (q.1.1:ℤ) (q.1.2:ℤ)
      hM hN hνX (hsα _ ham).1 (hsβ _ hbk).1
    have ha0 : 0 < a := by exact_mod_cast (lt_of_lt_of_le (by linarith : (0:ℝ) < Y) ha)
    have hr : Raw ν a b q := by
      apply (raw_iff_cross ν a b _ _ _ _ ha0 hd.1 hp).mpr
      simpa only [detval,prod1,prod2,Nat.cast_mul,mul_assoc] using hd.2
    simp [hd,hr]
  · simp only [hd, if_false, mul_zero]
    exact mul_nonneg (wt_nonneg α β q) (by split <;> norm_num)

lemma two_raw_bound (hTau1 : EngineHeadPlan.Tau1)
    (M N Y Sa Sb : ℝ) (ν : ℤ) (a b : ℕ) (α β : ℤ → ℂ)
    (hν : ν ≠ 0) (hM : 0 < M) (hN : 0 < N)
    (hνX : |(ν:ℝ)| < M*N) (hY : 1 ≤ Y) (hYX : Y^4 ≤ M*N)
    (ha0 : Y ≤ (a:ℝ)) (ha1 : (a:ℝ) ≤ 4*Y)
    (hb0 : Y ≤ (b:ℝ)) (hb1 : (b:ℝ) ≤ 4*Y)
    (hga : Int.gcd (a:ℤ) ν = 1) (hgb : Int.gcd (b:ℤ) ν = 1)
    (hα : ∀ z, ‖α z‖ ≤ Sa) (hβ : ∀ z, ‖β z‖ ≤ Sb)
    (hsα : ∀ m, α m ≠ 0 → M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M)
    (hsβ : ∀ s, β s ≠ 0 → N ≤ (s:ℝ) ∧ (s:ℝ) ≤ 2*N) :
    (∑ q ∈ Bbox M N, wt α β q *
      ((if Raw ν a b q then 1 else 0) + (if Det ν a b q then 1 else 0))) ≤
      120*(Sa*Sb)^2*((M*N)/Y)*(5+Real.log (M*N))^3 := by
  have hr := weighted_raw_bound hTau1 M N Y Sa Sb ν a b α β hν hM hN hνX hY hYX
    ha0 ha1 hb0 hb1 hga hgb hα hβ
  have hd : (∑ q ∈ Bbox M N, wt α β q * (if Det ν a b q then 1 else 0)) ≤
      ∑ q ∈ Bbox M N, wt α β q * (if Raw ν a b q then 1 else 0) := by
    apply Finset.sum_le_sum
    intro q _
    exact weighted_det_le_raw M N Y ν α β a b hM hN hY ha0 hνX hsα hsβ q
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end PairBound641
