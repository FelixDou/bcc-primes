import FundLemmaDefs

/-! Proofs of the five interface pins of `FundLemmaDefs.lean`. -/

namespace OwnerFundLemmaPins

open FundLemma
lemma primesLT_four : primesLT 4 = {2, 3} := by
  unfold primesLT
  rw [Nat.ceil_ofNat]
  decide

lemma lvl_nat (z D : ℕ) :
    lvl z D = (Finset.range D).filter
      (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z) := by
  simp only [lvl, Nat.ceil_natCast, Nat.cast_lt]

theorem primesPin : PrimesPin := by
  have hceil : ⌈(5 / 2 : ℝ)⌉₊ = 3 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  unfold PrimesPin primesLT
  rw [Nat.ceil_ofNat, Nat.ceil_ofNat, hceil]
  decide

theorem vPin : VPin := by
  intro g
  have hpf : Nat.primeFactors 6 = {2, 3} := by norm_num [Nat.primeFactors]
  simp [V, primesPin.2.1, primesLT_four, gm, Nat.primeFactors_one, hpf]

theorem lvlPin : LvlPin := by
  have hceil : ⌈(13 / 2 : ℝ)⌉₊ = 7 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  have hfirst : lvl 4 7 = {1, 2, 3, 6} := by
    calc
      lvl 4 7 = (Finset.range 7).filter
          (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < 4) := by
        simpa only [Nat.cast_ofNat] using (lvl_nat 4 7)
      _ = {1, 2, 3, 6} := by decide +kernel
  have hsecond : lvl 4 (13 / 2) = lvl 4 7 := by
    simp only [lvl, hceil, Nat.ceil_ofNat]
  have hthird : lvl 3 7 = {1, 2} := by
    calc
      lvl 3 7 = (Finset.range 7).filter
          (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < 3) := by
        simpa only [Nat.cast_ofNat] using (lvl_nat 3 7)
      _ = {1, 2} := by decide +kernel
  exact ⟨hfirst, hsecond.trans hfirst, hthird⟩

theorem siftPin : SiftPin := by
  have hsift : (Finset.range 7).filter
      (fun n : ℕ => ¬ 2 ∣ n ∧ ¬ 3 ∣ n) = {1, 5} := by decide
  have heven : (Finset.range 7).filter (fun n : ℕ => 2 ∣ n) = {0, 2, 4, 6} := by
    decide
  simp only [SiftPin, S, Ad, primesLT_four, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, hsift, heven]
  norm_num

theorem dimPin : DimPin := by
  intro κ z hκ w hw hwz
  have hV (t : ℝ) : V (fun _ => 0) t = 1 := by
    simp [V]
  rw [hV w, hV z, one_mul, mul_one]
  apply Real.one_le_rpow _ hκ
  have hw_one : (1 : ℝ) < w := lt_of_lt_of_le (by norm_num) hw
  apply (le_div_iff₀ (Real.log_pos hw_one)).2
  rw [one_mul]
  exact Real.log_le_log (lt_trans (by norm_num) hw_one) hwz.le

end OwnerFundLemmaPins
