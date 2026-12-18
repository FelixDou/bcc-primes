import HeadTargets

namespace Split608
open Dirty EngineEnd EngineHead

lemma aval_pos {X : Data} (a : Tup X) : 0 < aval a := by
  unfold aval
  apply Finset.prod_pos
  intro i _hi
  exact (Finset.mem_filter.mp (a i).property).2.pos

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

end Split608
