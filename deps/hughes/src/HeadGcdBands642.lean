import HeadPlan602

namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd
open scoped BigOperators
noncomputable section

lemma width_mono {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → 8 * c * w i ≤ w j) : Monotone w := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hh := hs i.castSucc i.succ rfl
    have hp := mul_nonneg (show 0 ≤ 8 * c - 1 by linarith) (hw i.castSucc)
    nlinarith

lemma width_sep {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → 8 * c * w i ≤ w j)
    (i j : Fin n) (hij : i < j) : c * w i ≤ w j := by
  let s : Fin n := ⟨i.val + 1, by have := j.isLt; exact lt_of_le_of_lt hij this⟩
  have hsj : s ≤ j := hij
  have hh := hs i s rfl
  have hm := width_mono w c hc hw hs hsj
  have hp := mul_nonneg (show 0 ≤ 7 * c by linarith) (hw i)
  nlinarith

lemma prime_band {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern}
    (hB : BHyp K0 hK0 c κ Cflat cY L X hX k)
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hb := (Finset.mem_filter.mp hp).1
  have hprime := (Finset.mem_filter.mp hp).2
  rw [hB.1 i] at hb
  have hn : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  exact ⟨hprime, (Finset.mem_filter.mp hb).2.2,
    (show (p : ℝ) ≤ (⌊Real.exp (c * X.w i)⌋₊ : ℕ) by exact_mod_cast hn).trans
      (Nat.floor_le (Real.exp_pos _).le)⟩

lemma bands_info {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern}
    (hB : BHyp K0 hK0 c κ Cflat cY L X hX k)
    (hc : 2 ≤ c) (hL : 1 ≤ L) (hC : 1 ≤ Cflat) :
    (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) ∧
    L ≤ BFirst K0 hK0 X hX ∧
    (∀ i : Fin X.K, ∀ p ∈ P X i, BFirst K0 hK0 X hX < (p : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hw : ∀ i : Fin X.K, 0 ≤ X.w i := fun i =>
    (mul_nonneg (by linarith : 0 ≤ Cflat) (Real.log_nonneg hL)).trans (hB.2.2.1 i)
  have hmono := width_mono X.w c hc hw hB.2.1
  have hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have hi := prime_band hB i p hpi
    have hj := prime_band hB j p hpj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hs := width_sep X.w c hc hw hB.2.1 i j hij
      have he := Real.exp_le_exp.mpr hs
      linarith
    · have hs := width_sep X.w c hc hw hB.2.1 j i hji
      have he := Real.exp_le_exp.mpr hs
      linarith
  let i0 : Fin X.K := Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)
  have hf : L ≤ BFirst K0 hK0 X hX := by
    calc
      L = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ L ^ Cflat := Real.rpow_le_rpow_of_exponent_le hL hC
      _ = Real.exp (Cflat * Real.log L) := by rw [Real.rpow_def_of_pos hL0]; congr 1 <;> ring
      _ ≤ Real.exp (X.w i0) := Real.exp_le_exp.mpr (hB.2.2.1 i0)
      _ = BFirst K0 hK0 X hX := rfl
  refine ⟨hdis, hf, ?_⟩
  intro i p hp
  have hm : X.w i0 ≤ X.w i := hmono (show i0 ≤ i by exact Nat.zero_le _)
  exact (Real.exp_le_exp.mpr hm).trans_lt (prime_band hB i p hp).2.1

lemma tuple_coprime {X : Data} (ν : ℤ)
    (hν : ν ≠ 0) (hf : ∀ i : Fin X.K, ∀ p ∈ P X i, |(ν : ℝ)| < (p : ℝ))
    (a : Tup X) : Int.gcd (aval a : ℤ) ν = 1 := by
  have hν0 : 0 < ν.natAbs := Int.natAbs_pos.mpr hν
  have hcop : Nat.Coprime (aval a) ν.natAbs := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i _
    have hp := (Finset.mem_filter.mp (a i).2).2
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd hν0 hd
    have hreal : ((a i).1 : ℝ) ≤ |(ν : ℝ)| := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using
        (show ((a i).1 : ℝ) ≤ (ν.natAbs : ℝ) by exact_mod_cast hle)
    exact (not_lt_of_ge hreal) (hf i (a i).1 (a i).2)
  simpa [Int.gcd_def] using hcop

lemma collision_bound (X : Data) (f v0 : ℝ) (hf : 0 < f) (hv0 : 0 < v0)
    (hV : ∀ i : Fin X.K, v0 ≤ Vb X i)
    (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j))
    (hp : ∀ i : Fin X.K, ∀ p ∈ P X i, f < (p : ℝ)) :
    (∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
      (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j)) ≤ (X.K : ℝ) / (v0 * f) := by
  classical
  have hVp : ∀ i : Fin X.K, 0 < Vb X i := fun i => hv0.trans_le (hV i)
  have hdiag : (∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
      (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j)) =
      ∑ i : Fin X.K, ∑ p ∈ P X i, (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Finset.disjoint_iff_inter_eq_empty.mp (hdis i j (Ne.symm hji))]
      simp
    · simp
  rw [hdiag]
  calc
    _ ≤ ∑ i : Fin X.K, (1 / f) * (1 / v0) := by
      apply Finset.sum_le_sum
      intro i _
      have hVi := hVp i
      calc
        _ ≤ ∑ p ∈ P X i, ((1 / f) * (1 / (Vb X i * Vb X i))) * (1 / (p : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hpi
          have hp0 : 0 < (p : ℝ) := hf.trans (hp i p hpi)
          have hinv := one_div_le_one_div_of_le hf (hp i p hpi).le
          calc
            _ = (1 / (p : ℝ)) * ((1 / (Vb X i * Vb X i)) * (1 / (p : ℝ))) := by
              field_simp <;> ring
            _ ≤ (1 / f) * ((1 / (Vb X i * Vb X i)) * (1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = _ := by ring
        _ = (1 / f) * (1 / Vb X i) := by
          rw [← Finset.mul_sum]
          change (1 / f * (1 / (Vb X i * Vb X i))) * Vb X i = _
          field_simp
        _ ≤ (1 / f) * (1 / v0) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hv0 (hV i)) (by positivity)
    _ = (X.K : ℝ) / (v0 * f) := by simp; ring

end
end HeadGcd642
