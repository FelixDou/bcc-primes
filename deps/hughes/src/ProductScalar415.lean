import EngineBParts

namespace ProductProof415
open scoped BigOperators
open Dirty Engine EngineBParts

theorem start_bounds (K : ℕ) (hK : 1 ≤ K) (κ Cflat L : ℝ)
    (hκ : 0 < κ) (hC : 30 * κ * (K : ℝ) + 1 ≤ Cflat)
    (hL : Real.exp (30 * (K : ℝ)) ≤ L) :
    0 < L ∧ 30 * (K : ℝ) ≤ Real.log L ∧ 0 ≤ Real.log L ∧ 1 ≤ Cflat := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hlog : 30 * (K : ℝ) ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos _) hL
  have hC1 : 1 ≤ Cflat := by nlinarith
  exact ⟨hLp, hlog, by linarith, hC1⟩

theorem choices_bound (K : ℕ) (hK : 1 ≤ K) (κ Cflat L w : ℝ) (J : ℕ)
    (hκ : 0 < κ) (hC : 30 * κ * (K : ℝ) + 1 ≤ Cflat)
    (hL : Real.exp (30 * (K : ℝ)) ≤ L)
    (hw : Cflat * Real.log L ≤ w) (hJ : (J : ℝ) ≤ L ^ κ) :
    ((J + 1 : ℕ) : ℝ) ^ K ≤ Real.exp (w / 30) := by
  obtain ⟨hLp, hlog, hlog0, hC1⟩ := start_bounds K hK κ Cflat L hκ hC hL
  have hp : 1 ≤ L ^ κ := by
    rw [Real.rpow_def_of_pos hLp]
    exact Real.one_le_exp (mul_nonneg hlog0 hκ.le)
  have hJp : (0 : ℝ) < (J + 1 : ℕ) := by positivity
  have htwo : ((J + 1 : ℕ) : ℝ) ≤ 2 * L ^ κ := by
    push_cast
    linarith
  have hjlog : Real.log ((J + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log L * κ := by
    have ht := Real.log_le_log hJp htwo
    rw [Real.log_mul (by norm_num) (ne_of_gt (by positivity : 0 < L ^ κ)),
      Real.log_rpow hLp] at ht
    simpa [mul_comm] using ht
  have hlog2 : Real.log 2 ≤ (1 : ℝ) := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at ht
    exact ht
  have hq : 30 * ((K : ℝ) * Real.log ((J + 1 : ℕ) : ℝ)) ≤ w := by
    have hmul := mul_le_mul_of_nonneg_left hjlog (by positivity : (0 : ℝ) ≤ K)
    have htwoMul := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ K)
    have hCmul := mul_le_mul_of_nonneg_right hC hlog0
    nlinarith
  rw [← Real.exp_log hJp, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

theorem weights_monotone (K : ℕ) (w : Fin K → ℝ) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ w i)
    (hstep : ∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j) :
    Monotone w := by
  cases K with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := hstep i.castSucc i.succ rfl
    have hp := hw i.castSucc
    nlinarith

theorem prefix_bound (K : ℕ) (w : Fin K → ℝ) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ w i)
    (hstep : ∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j)
    (m : Fin K) :
    (8 * c - 1) * (∑ i ∈ Finset.univ.filter (fun i : Fin K => i < m), w i) ≤ w m := by
  classical
  have aux : ∀ n : ℕ, ∀ hn : n < K,
      (8 * c - 1) * (∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val < n), w i) ≤
        w ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      simpa using hw ⟨0, hn⟩
    | succ n ih =>
      intro hn
      have hn' : n < K := by omega
      have heq : Finset.univ.filter (fun i : Fin K => i.val < n + 1) =
          insert ⟨n, hn'⟩ (Finset.univ.filter (fun i : Fin K => i.val < n)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          by_cases he : i.val = n
          · exact Or.inl (Fin.ext he)
          · exact Or.inr (by omega)
        · rintro (rfl | hi) <;> simp_all <;> omega
      rw [heq, Finset.sum_insert (by simp)]
      have hp := ih hn'
      have hs := hstep ⟨n, hn'⟩ ⟨n+1, hn⟩ rfl
      nlinarith
  exact aux m.val m.isLt

theorem weighted_prefix_bound (K : ℕ) (w : Fin K → ℝ) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ w i)
    (hstep : ∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j)
    (m : Fin K) :
    c * (∑ i ∈ Finset.univ.filter (fun i : Fin K => i < m), w i) ≤ 2 * w m / 15 := by
  classical
  have h := prefix_bound K w c hc hw hstep m
  have hs : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => i < m), w i :=
    Finset.sum_nonneg (fun i _ => hw i)
  nlinarith [mul_nonneg (by linarith : 0 ≤ c - 2) hs]

end ProductProof415
