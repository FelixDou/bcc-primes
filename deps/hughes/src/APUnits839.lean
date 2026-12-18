import APThreshold839

namespace ArcPointGate839.Units
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd

theorem spaced_separation (K : ℕ) (w : Fin K → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hp : ∀ i, 0 < w i) (hs : ∀ i j : Fin K, i.val + 1 = j.val → 8 * c * w i ≤ w j) :
    ∀ i j : Fin K, i < j → c * w i < w j := by
  have hstep (i j : Fin K) (hij : i.val + 1 = j.val) : c * w i < w j := by
    have hcw : 0 < c * w i := mul_pos (by linarith) (hp i)
    linarith [hs i j hij]
  cases K with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    have hm : Monotone w := Fin.monotone_iff_le_succ.mpr (fun i => by
      have hwi : w i.castSucc ≤ c * w i.castSucc := by nlinarith [hp i.castSucc]
      exact hwi.trans (hstep i.castSucc i.succ rfl).le)
    intro i j hij
    let l : Fin (n + 1) := ⟨i.val + 1, by have hj := j.isLt; change i.val < j.val at hij; omega⟩
    exact (hstep i l rfl).trans_le (hm (by change i.val + 1 ≤ j.val; exact hij))

theorem tuple_squarefree (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ Cflat cY L : ℝ) (X : Data) (hX : X.K = K0) (k : Kern)
    (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (hc : 2 ≤ c) (hC : 0 < Cflat)
    (hL : 1 < L) (a : Tup X) : Squarefree (aval a) := by
  have hw (i : Fin X.K) : 0 < X.w i :=
    (mul_pos hC (Real.log_pos hL)).trans_le (hb.2.2.1 i)
  have hsep := spaced_separation X.K X.w c (by linarith) hw hb.2.1
  have hmem (i : Fin X.K) :
      (a i).val ∈ (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := by
    rw [← hb.1 i]
    exact (Finset.mem_filter.mp (a i).property).1
  have hu (i : Fin X.K) : ((a i).val : ℝ) ≤ Real.exp (c * X.w i) :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hmem i)).1))
  have hl (i : Fin X.K) : Real.exp (X.w i) < ((a i).val : ℝ) :=
    (Finset.mem_filter.mp (hmem i)).2.2
  have hd (i j : Fin X.K) (hij : i ≠ j) : (a i).val ≠ (a j).val := by
    intro he
    have he' : ((a i).val : ℝ) = (a j).val := by exact_mod_cast he
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hexp := Real.exp_lt_exp.mpr (hsep i j hij)
      linarith [hu i, hl j]
    · have hexp := Real.exp_lt_exp.mpr (hsep j i hji)
      linarith [hu j, hl i]
  have hp (i : Fin X.K) : (a i).val.Prime := (Finset.mem_filter.mp (a i).property).2
  change Squarefree (∏ i : Fin X.K, (a i).val)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    change IsRelPrime (a i).val (a j).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (hd i j hij)
  · intro i _
    exact (hp i).squarefree

theorem tuple_coprime (X : Data) (q : ℕ) (hq : 1 ≤ q)
    (hlarge : ∀ i : Fin X.K, ∀ p ∈ P X i, q < p) (a : Tup X) :
    Nat.Coprime (aval a) q := by
  change Nat.Coprime (∏ i : Fin X.K, (a i).val) q
  apply Nat.Coprime.prod_left
  intro i _
  apply (Nat.Prime.coprime_iff_not_dvd (Finset.mem_filter.mp (a i).property).2).mpr
  exact Nat.not_dvd_of_pos_of_lt (by omega) (hlarge i (a i).val (a i).property)

theorem sifted_coprime (q : ℕ) (hq : 1 ≤ q) (Z : ℝ) (hqZ : (q : ℝ) ≤ Z)
    (n : ℤ) (hn : 0 ≤ n)
    (hs : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ n) :
    Nat.Coprime n.toNat q := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpq hpn
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) hpq
  have hpZ : (p : ℝ) ≤ Z := hpqR.trans hqZ
  apply hs p hp hpZ
  have hcast : (p : ℤ) ∣ (n.toNat : ℤ) := by exact_mod_cast hpn
  simpa only [Int.toNat_of_nonneg hn] using hcast

end ArcPointGate839.Units
