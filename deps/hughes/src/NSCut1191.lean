import NoShiuPlan

/-!
# `NoShiuPlan.CutOffNS` from `NoShiuPlan.ShortRange`

Fresh namespace `NSCut1191`. Adapted from Cofactor's CutOff975.lean (603 lines, `CofPlan.BandShiu →
CofPlan.CutOff`). Unchanged: sections 0-3 (cells, pointwise bound, regrouping), `eventually_two_logpow_le`, `sep_bound2`.
Changed: the fibre bound stops at `τ(n)` (it went on to `τ(n)^3` only to match BandShiu); `strips_ok` drops
`x^{3/4} ≤ H` and adds `J ≤ T`; `final_bound` now takes the short-range bound `C ((H+1)x)^{1/2} L^{15/2}`
and returns `x L^{C + 8 - B/2}` (`(H+1)x ≤ 3Tx/J ≤ 4 fa^2 x^2 / L^B`); the theorem calls `ShortRange` at
`b = 1`, `c_Y = 2 fa` in place of `BandShiu`. Uses exactly ShortRange.
-/

namespace NSCut1191

open CofPlan Dirty EngineEnd Finset

open Classical
/-! ## 0. Small facts -/

lemma norm_sig_le_one (ξ : ℕ → ℂ) (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hξ p)

lemma WX_nonneg (X : Data) (N : ℤ) : 0 ≤ WX X N := by
  unfold WX
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> norm_num

/-! ## 1. Cells -/

lemma cellLo_succ (M : ℝ) (J j : ℕ) : cellLo M J (j + 1) = cellLo M J j + M / J := by
  unfold cellLo
  push_cast
  ring

lemma cellLo_ge (M : ℝ) (J j : ℕ) (hM : 0 ≤ M) : M ≤ cellLo M J j := by
  unfold cellLo
  have : 0 ≤ (j : ℝ) * M / J := by positivity
  linarith

lemma cellLo_mono (M : ℝ) (J : ℕ) (hM : 0 ≤ M) {i j : ℕ} (h : i ≤ j) :
    cellLo M J i ≤ cellLo M J j := by
  unfold cellLo
  have hi : (i : ℝ) ≤ j := by exact_mod_cast h
  have : (i : ℝ) * M / J ≤ (j : ℝ) * M / J := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hi hM
  linarith

lemma exists_cell (M : ℝ) (J : ℕ) (hM : 0 < M) (hJ : 1 ≤ J) (m : ℝ) (h1 : M < m)
    (h2 : m ≤ 2 * M) : ∃ j, j < J ∧ cellLo M J j < m ∧ m ≤ cellLo M J (j + 1) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hMne : M ≠ 0 := hM.ne'
  have hJne : (J : ℝ) ≠ 0 := hJr.ne'
  set t : ℝ := (m - M) * J / M with ht
  have hmM : 0 < m - M := by linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have htJ : t ≤ J := by
    rw [ht, div_le_iff₀ hM]
    nlinarith
  have hc1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht0).ne'
  have h5 : t * M / J = m - M := by
    rw [ht]
    field_simp
  refine ⟨⌈t⌉₊ - 1, ?_, ?_, ?_⟩
  · have : ⌈t⌉₊ ≤ J := Nat.ceil_le.mpr htJ
    omega
  · unfold cellLo
    have hcast : ((⌈t⌉₊ - 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1]
      simp
    rw [hcast]
    have h3' := Nat.ceil_lt_add_one ht0.le
    have h3 : ((⌈t⌉₊ : ℝ) - 1) < t := by linarith
    have h4 : ((⌈t⌉₊ : ℝ) - 1) * M / J < t * M / J := by
      apply div_lt_div_of_pos_right _ hJr
      exact mul_lt_mul_of_pos_right h3 hM
    linarith
  · unfold cellLo
    have hcast : ((⌈t⌉₊ - 1 + 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) := by
      rw [Nat.sub_add_cancel hc1]
    rw [hcast]
    have h3 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
    have h4 : t * M / J ≤ (⌈t⌉₊ : ℝ) * M / J := by
      apply div_le_div_of_nonneg_right _ hJr.le
      exact mul_le_mul_of_nonneg_right h3 hM.le
    linarith

lemma cell_unique (M : ℝ) (J : ℕ) (hM : 0 ≤ M) (m : ℝ) {i j : ℕ}
    (hi : cellLo M J i < m ∧ m ≤ cellLo M J (i + 1))
    (hj : cellLo M J j < m ∧ m ≤ cellLo M J (j + 1)) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := cellLo_mono M J hM (Nat.succ_le_of_lt h)
    linarith [hi.2, hj.1]
  · have := cellLo_mono M J hM (Nat.succ_le_of_lt h)
    linarith [hj.2, hi.1]

lemma sum_cells (M : ℝ) (J : ℕ) (hM : 0 < M) (hJ : 1 ≤ J) (m : ℝ) (h1 : M < m) (h2 : m ≤ 2 * M)
    (F : ℕ → ℂ) :
    ∃ j0, j0 < J ∧ cellLo M J j0 < m ∧ m ≤ cellLo M J (j0 + 1) ∧
      ∑ j ∈ range J, (if cellLo M J j < m ∧ m ≤ cellLo M J (j + 1) then F j else 0) = F j0 := by
  obtain ⟨j0, hj0J, hj0a, hj0b⟩ := exists_cell M J hM hJ m h1 h2
  refine ⟨j0, hj0J, hj0a, hj0b, ?_⟩
  rw [Finset.sum_eq_single j0]
  · rw [if_pos ⟨hj0a, hj0b⟩]
  · intro j _ hj
    rw [if_neg]
    intro hc
    exact hj (cell_unique M J hM.le m hc ⟨hj0a, hj0b⟩)
  · intro h
    exact absurd (Finset.mem_range.mpr hj0J) h

/-! ## 2. The pointwise bound -/

lemma point_bound (d : ℕ) (ν : ℤ) (M T U : ℝ) (J : ℕ) (γ : ℤ → ℂ) (α β : ℤ → ℂ)
    (hJ : 1 ≤ J) (hM : 1 ≤ M) (hU : 0 ≤ U)
    (hγ : ∀ h, ‖γ h‖ ≤ 1)
    (hαs : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ k, ‖β k‖ ≤ U)
    (m k : ℤ) (hk : 1 ≤ k) :
    ‖(if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T ∧ (d : ℤ) ∣ m * k + ν then
          γ ((m * k + ν) / (d : ℤ)) * α m * β k else 0) -
        ∑ j ∈ range J, (if (d : ℤ) ∣ m * k + ν then
          γ ((m * k + ν) / (d : ℤ)) * cellA M J j α m * cellB M T J j β k else 0)‖ ≤
      U * ((if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ T + T / J then (1 : ℝ) else 0) +
           (if 2 * T * J / (J + 1) < ((m * k : ℤ) : ℝ) ∧
               ((m * k : ℤ) : ℝ) ≤ 2 * T * J / (J + 1) + 2 * T / (J + 1) then (1 : ℝ) else 0)) *
        (if (d : ℤ) ∣ m * k + ν then (1 : ℝ) else 0) := by
  have hR1 : (0 : ℝ) ≤
      (if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ T + T / J then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hR2 : (0 : ℝ) ≤
      (if 2 * T * J / (J + 1) < ((m * k : ℤ) : ℝ) ∧
          ((m * k : ℤ) : ℝ) ≤ 2 * T * J / (J + 1) + 2 * T / (J + 1) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases hd : (d : ℤ) ∣ m * k + ν
  swap
  · have hz : ∀ j ∈ range J, (if (d : ℤ) ∣ m * k + ν then
          γ ((m * k + ν) / (d : ℤ)) * cellA M J j α m * cellB M T J j β k else 0) = 0 := by
      intro j _
      rw [if_neg hd]
    rw [Finset.sum_eq_zero hz, if_neg (fun h => hd h.2.2), if_neg hd, sub_zero, norm_zero,
      mul_zero]
  rw [if_pos hd, mul_one]
  by_cases hα0 : α m = 0
  · have hz : ∀ j ∈ range J, (if (d : ℤ) ∣ m * k + ν then
          γ ((m * k + ν) / (d : ℤ)) * cellA M J j α m * cellB M T J j β k else 0) = 0 := by
      intro j _
      rw [if_pos hd]
      unfold cellA
      split_ifs <;> simp [hα0]
    have h0 : (if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T ∧ (d : ℤ) ∣ m * k + ν then
          γ ((m * k + ν) / (d : ℤ)) * α m * β k else (0 : ℂ)) = 0 := by
      rw [hα0]
      simp
    rw [Finset.sum_eq_zero hz, sub_zero, h0, norm_zero]
    exact mul_nonneg hU (add_nonneg hR1 hR2)
  obtain ⟨hm1, hm2⟩ := hαs m hα0
  obtain ⟨j0, hj0J, hj0a, hj0b, hsum⟩ := sum_cells M J (by linarith) hJ (m : ℝ) hm1 hm2
    (fun j => γ ((m * k + ν) / (d : ℤ)) * α m * cellB M T J j β k)
  have hS : ∑ j ∈ range J, (if (d : ℤ) ∣ m * k + ν then
        γ ((m * k + ν) / (d : ℤ)) * cellA M J j α m * cellB M T J j β k else 0)
      = γ ((m * k + ν) / (d : ℤ)) * α m * cellB M T J j0 β k := by
    rw [← hsum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [if_pos hd]
    unfold cellA
    split_ifs <;> simp
  rw [hS]
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show (0 : ℤ) < k by omega)
  have hmk : ((m * k : ℤ) : ℝ) = (m : ℝ) * (k : ℝ) := by push_cast; ring
  have hab : cellLo M J (j0 + 1) = cellLo M J j0 + M / J := cellLo_succ M J j0
  have haM : M ≤ cellLo M J j0 := cellLo_ge M J j0 (by linarith)
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by linarith
  have hMJ : M / J ≤ cellLo M J j0 / J := div_le_div_of_nonneg_right haM hJpos.le
  by_cases hB : T < cellLo M J j0 * (k : ℝ) ∧ cellLo M J (j0 + 1) * (k : ℝ) ≤ 2 * T
  · have hc1 : T < ((m * k : ℤ) : ℝ) := by
      rw [hmk]
      have : cellLo M J j0 * k < m * k := mul_lt_mul_of_pos_right hj0a hk0
      linarith [hB.1]
    have hc2 : ((m * k : ℤ) : ℝ) ≤ 2 * T := by
      rw [hmk]
      have : (m : ℝ) * k ≤ cellLo M J (j0 + 1) * k := mul_le_mul_of_nonneg_right hj0b hk0.le
      linarith [hB.2]
    have hcB : cellB M T J j0 β k = β k := by
      unfold cellB
      rw [if_pos hB]
    rw [if_pos ⟨hc1, hc2, hd⟩, hcB, sub_self, norm_zero]
    exact mul_nonneg hU (add_nonneg hR1 hR2)
  · have hcB : cellB M T J j0 β k = 0 := by
      unfold cellB
      rw [if_neg hB]
    rw [hcB, mul_zero, sub_zero]
    by_cases hc : T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T
    · rw [if_pos ⟨hc.1, hc.2, hd⟩]
      have hn : ‖γ ((m * k + ν) / (d : ℤ)) * α m * β k‖ ≤ U := by
        rw [norm_mul, norm_mul]
        have h1 := hγ ((m * k + ν) / (d : ℤ))
        have h2 := hα m
        have h3 := hβ k
        have h4 : 0 ≤ ‖γ ((m * k + ν) / (d : ℤ))‖ := norm_nonneg _
        have h5 : 0 ≤ ‖α m‖ := norm_nonneg _
        have h6 : 0 ≤ ‖β k‖ := norm_nonneg _
        calc ‖γ ((m * k + ν) / (d : ℤ))‖ * ‖α m‖ * ‖β k‖ ≤ 1 * 1 * U := by
              apply mul_le_mul (mul_le_mul h1 h2 h5 (by norm_num)) h3 h6 (by norm_num)
          _ = U := by ring
      have hI : (1 : ℝ) ≤
          (if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ T + T / J then (1 : ℝ) else 0) +
          (if 2 * T * J / (J + 1) < ((m * k : ℤ) : ℝ) ∧
              ((m * k : ℤ) : ℝ) ≤ 2 * T * J / (J + 1) + 2 * T / (J + 1) then (1 : ℝ) else 0) := by
        rcases not_and_or.mp hB with h | h
        · push_neg at h
          have hle : ((m * k : ℤ) : ℝ) ≤ T + T / J := by
            rw [hmk]
            have e1 : (m : ℝ) * k ≤ cellLo M J (j0 + 1) * k :=
              mul_le_mul_of_nonneg_right hj0b hk0.le
            have e2 : M / J * k ≤ cellLo M J j0 / J * k := mul_le_mul_of_nonneg_right hMJ hk0.le
            have e3 : cellLo M J j0 / J * k = cellLo M J j0 * k / J := by ring
            have e4 : cellLo M J j0 * k / J ≤ T / J := div_le_div_of_nonneg_right h hJpos.le
            have e5 : cellLo M J (j0 + 1) * k = cellLo M J j0 * k + M / J * k := by
              rw [hab]
              ring
            linarith
          rw [if_pos ⟨hc.1, hle⟩]
          linarith [hR2]
        · push_neg at h
          have hlt : 2 * T * J / (J + 1) < ((m * k : ℤ) : ℝ) := by
            rw [hmk, div_lt_iff₀ (by linarith)]
            have e1 : cellLo M J (j0 + 1) * J = cellLo M J j0 * J + M := by
              rw [hab]
              field_simp
            have e2 : cellLo M J (j0 + 1) * J ≤ cellLo M J j0 * (J + 1) := by
              rw [e1]
              linarith
            have e3 : cellLo M J j0 * (J + 1) < m * (J + 1) :=
              mul_lt_mul_of_pos_right hj0a (by linarith)
            have e4 : 2 * T * J < cellLo M J (j0 + 1) * k * J := mul_lt_mul_of_pos_right h hJpos
            have e5 : cellLo M J (j0 + 1) * J * k ≤ cellLo M J j0 * (J + 1) * k :=
              mul_le_mul_of_nonneg_right e2 hk0.le
            have e6 : cellLo M J j0 * (J + 1) * k < m * (J + 1) * k :=
              mul_lt_mul_of_pos_right e3 hk0
            have e7 : cellLo M J (j0 + 1) * k * J = cellLo M J (j0 + 1) * J * k := by ring
            have e8 : (m : ℝ) * (J + 1) * k = m * k * (J + 1) := by ring
            linarith
          have h2T : ((m * k : ℤ) : ℝ) ≤ 2 * T * J / (J + 1) + 2 * T / (J + 1) := by
            have hJ1 : (J : ℝ) + 1 ≠ 0 := by linarith
            have : 2 * T * J / (J + 1) + 2 * T / (J + 1) = 2 * T := by
              field_simp
            rw [this]
            exact hc.2
          have hc2' : 2 * T * J / (J + 1) < ((m * k : ℤ) : ℝ) ∧
              ((m * k : ℤ) : ℝ) ≤ 2 * T * J / (J + 1) + 2 * T / (J + 1) := ⟨hlt, h2T⟩
          rw [if_pos hc2']
          linarith [hR1]
      calc _ ≤ U := hn
        _ = U * 1 := (mul_one U).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hI hU
    · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), norm_zero]
      exact mul_nonneg hU (add_nonneg hR1 hR2)

/-! ## 3. Regrouping -/

lemma sep_identity (X : Data) (ν : ℤ) (M N T : ℝ) (J : ℕ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) :
    HypSum X ν M N T γ ξ α β -
        ∑ j ∈ range J, EngineAsm.EngSum X ν M N γ ξ (cellA M J j α) (cellB M T J j β)
      = ∑ a : Tup X, sig ξ (aval a) * ∑ m ∈ Icc (1 : ℤ) ⌊2 * M⌋, ∑ k ∈ Icc (1 : ℤ) ⌊2 * N⌋,
          ((if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T ∧
                ((aval a : ℕ) : ℤ) ∣ m * k + ν then
              γ ((m * k + ν) / ((aval a : ℕ) : ℤ)) * α m * β k else 0) -
            ∑ j ∈ range J, (if ((aval a : ℕ) : ℤ) ∣ m * k + ν then
              γ ((m * k + ν) / ((aval a : ℕ) : ℤ)) * cellA M J j α m * cellB M T J j β k
              else 0)) := by
  have h1 : ∑ j ∈ range J, EngineAsm.EngSum X ν M N γ ξ (cellA M J j α) (cellB M T J j β) =
      ∑ a : Tup X, sig ξ (aval a) * ∑ m ∈ Icc (1 : ℤ) ⌊2 * M⌋, ∑ k ∈ Icc (1 : ℤ) ⌊2 * N⌋,
        ∑ j ∈ range J, (if ((aval a : ℕ) : ℤ) ∣ m * k + ν then
            γ ((m * k + ν) / ((aval a : ℕ) : ℤ)) * cellA M J j α m * cellB M T J j β k
            else 0) := by
    unfold EngineAsm.EngSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_comm]
  rw [h1]
  unfold HypSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_sub_distrib]

lemma sep_bound (X : Data) (ν : ℤ) (M N T U : ℝ) (J : ℕ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ)
    (hJ : 1 ≤ J) (hM : 1 ≤ M) (hU : 0 ≤ U)
    (hγ : ∀ h, ‖γ h‖ ≤ 1) (hξ : ∀ p, ‖ξ p‖ ≤ 1)
    (hαs : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ k, ‖β k‖ ≤ U) :
    ‖HypSum X ν M N T γ ξ α β -
        ∑ j ∈ range J, EngineAsm.EngSum X ν M N γ ξ (cellA M J j α) (cellB M T J j β)‖
      ≤ U * ∑ m ∈ Icc (1 : ℤ) ⌊2 * M⌋, ∑ k ∈ Icc (1 : ℤ) ⌊2 * N⌋,
          ((if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ T + T / J then (1 : ℝ) else 0) +
           (if 2 * T * J / (J + 1) < ((m * k : ℤ) : ℝ) ∧
               ((m * k : ℤ) : ℝ) ≤ 2 * T * J / (J + 1) + 2 * T / (J + 1) then (1 : ℝ) else 0)) *
          WX X (m * k + ν) := by
  rw [sep_identity]
  refine le_trans (norm_sum_le _ _) ?_
  have step : ∀ a : Tup X,
      ‖sig ξ (aval a) * ∑ m ∈ Icc (1 : ℤ) ⌊2 * M⌋, ∑ k ∈ Icc (1 : ℤ) ⌊2 * N⌋,
          ((if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T ∧
                ((aval a : ℕ) : ℤ) ∣ m * k + ν then
              γ ((m * k + ν) / ((aval a : ℕ) : ℤ)) * α m * β k else 0) -
            ∑ j ∈ range J, (if ((aval a : ℕ) : ℤ) ∣ m * k + ν then
              γ ((m * k + ν) / ((aval a : ℕ) : ℤ)) * cellA M J j α m * cellB M T J j β k
              else 0))‖ ≤
        ∑ m ∈ Icc (1 : ℤ) ⌊2 * M⌋, ∑ k ∈ Icc (1 : ℤ) ⌊2 * N⌋,
          U * ((if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ T + T / J then (1 : ℝ) else 0) +
           (if 2 * T * J / (J + 1) < ((m * k : ℤ) : ℝ) ∧
               ((m * k : ℤ) : ℝ) ≤ 2 * T * J / (J + 1) + 2 * T / (J + 1) then (1 : ℝ) else 0)) *
          (if ((aval a : ℕ) : ℤ) ∣ m * k + ν then (1 : ℝ) else 0) := by
    intro a
    rw [norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (norm_sig_le_one ξ hξ _)) ?_
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    intro m _
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    intro k hk
    exact point_bound (aval a) ν M T U J γ α β hJ hM hU hγ hαs hα hβ m k
      (Finset.mem_Icc.mp hk).1
  refine le_trans (Finset.sum_le_sum (fun a _ => step a)) (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold WX
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring

/-! ## 4. Fibres -/

lemma fiber_bound1 (A B : ℤ) (Y H : ℝ) (hY : 0 ≤ Y) (_hH : 0 ≤ H) (g : ℤ → ℝ)
    (hg : ∀ z, 0 ≤ g z) :
    ∑ m ∈ Icc (1 : ℤ) A, ∑ k ∈ Icc (1 : ℤ) B,
      (if Y < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ Y + H then (1 : ℝ) else 0) * g (m * k)
      ≤ ∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊, ((n.divisors.card : ℝ)) * g n := by
  rw [← Finset.sum_product' (f := fun m k =>
    (if Y < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ Y + H then (1 : ℝ) else 0) * g (m * k))]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  set s := (Icc (1 : ℤ) A ×ˢ Icc (1 : ℤ) B).filter
    (fun p : ℤ × ℤ => Y < ((p.1 * p.2 : ℤ) : ℝ) ∧ ((p.1 * p.2 : ℤ) : ℝ) ≤ Y + H) with hs
  have hpos : ∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    intro p hp
    rw [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact ⟨hp.1.1.1, hp.1.2.1⟩
  have hcastz : ∀ z : ℤ, 0 ≤ z → (((z.toNat : ℕ) : ℝ)) = (z : ℝ) := by
    intro z hz
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
  have hmaps : ∀ p ∈ s, (p.1 * p.2).toNat ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊ := by
    intro p hp
    have hp' := hp
    rw [hs, Finset.mem_filter] at hp'
    obtain ⟨h1, h2⟩ := hpos p hp
    have h0 : 0 ≤ p.1 * p.2 := by positivity
    rw [Finset.mem_Ioc, Nat.floor_lt hY, Nat.le_floor_iff (by linarith), hcastz _ h0]
    exact hp'.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 : n ≠ 0 := by
    rw [Finset.mem_Ioc] at hn
    omega
  have hfib : ∀ p ∈ s.filter (fun p : ℤ × ℤ => (p.1 * p.2).toNat = n),
      p.1 * p.2 = (n : ℤ) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨h1, h2⟩ := hpos p hp.1
    have h0 : 0 ≤ p.1 * p.2 := by positivity
    rw [← hp.2, Int.toNat_of_nonneg h0]
  rw [Finset.sum_congr rfl (fun p hp => by rw [hfib p hp]), Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg n)
  have hcard : (s.filter (fun p : ℤ × ℤ => (p.1 * p.2).toNat = n)).card ≤ n.divisors.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.1.toNat)
    · intro p hp
      have hp' : p ∈ s.filter (fun p : ℤ × ℤ => (p.1 * p.2).toNat = n) := hp
      have hpn := hfib p hp'
      rw [Finset.mem_filter] at hp'
      obtain ⟨h1, h2⟩ := hpos p hp'.1
      simp only [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨⟨p.2.toNat, ?_⟩, hn0⟩
      have : ((p.1.toNat * p.2.toNat : ℕ) : ℤ) = (n : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        exact hpn
      exact_mod_cast this.symm
    · intro p hp q hq hpq
      have hp' : p ∈ s.filter (fun p : ℤ × ℤ => (p.1 * p.2).toNat = n) := hp
      have hq' : q ∈ s.filter (fun p : ℤ × ℤ => (p.1 * p.2).toNat = n) := hq
      have hpn := hfib p hp'
      have hqn := hfib q hq'
      rw [Finset.mem_filter] at hp' hq'
      obtain ⟨hp1, hp2⟩ := hpos p hp'.1
      obtain ⟨hq1, hq2⟩ := hpos q hq'.1
      simp only at hpq
      have e1 : p.1 = q.1 := by
        have : ((p.1.toNat : ℕ) : ℤ) = ((q.1.toNat : ℕ) : ℤ) := by rw [hpq]
        rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
      have e2 : p.2 = q.2 := by
        have h3 : p.1 * p.2 = p.1 * q.2 := by rw [hpn]; rw [e1]; exact hqn.symm
        exact mul_left_cancel₀ (by omega) h3
      exact Prod.ext e1 e2
  exact_mod_cast hcard

/-! ## 5. Bookkeeping for the two end ranges -/

lemma eventually_two_logpow_le (B : ℝ) :
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → 2 * Real.log x ^ B ≤ x ^ (1 / 4 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := h.and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp h2
  refine ⟨x1, fun x hx => ?_⟩
  obtain ⟨hb, hx1'⟩ := hx1 x hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1'
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog B),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
  linarith

/-! ## 6. The split form of the separation, and the final arithmetic -/

lemma sep_bound2 (X : Data) (ν : ℤ) (M N T U : ℝ) (J : ℕ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ)
    (hJ : 1 ≤ J) (hM : 1 ≤ M) (hU : 0 ≤ U)
    (hγ : ∀ h, ‖γ h‖ ≤ 1) (hξ : ∀ p, ‖ξ p‖ ≤ 1)
    (hαs : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ k, ‖β k‖ ≤ U) :
    ‖HypSum X ν M N T γ ξ α β -
        ∑ j ∈ range J, EngineAsm.EngSum X ν M N γ ξ (cellA M J j α) (cellB M T J j β)‖
      ≤ U * ((∑ m ∈ Icc (1 : ℤ) ⌊2 * M⌋, ∑ k ∈ Icc (1 : ℤ) ⌊2 * N⌋,
            (if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ T + T / J then (1 : ℝ) else 0) *
              (fun z : ℤ => WX X (z + ν)) (m * k)) +
          (∑ m ∈ Icc (1 : ℤ) ⌊2 * M⌋, ∑ k ∈ Icc (1 : ℤ) ⌊2 * N⌋,
            (if 2 * T * J / (J + 1) < ((m * k : ℤ) : ℝ) ∧
               ((m * k : ℤ) : ℝ) ≤ 2 * T * J / (J + 1) + 2 * T / (J + 1) then (1 : ℝ) else 0) *
              (fun z : ℤ => WX X (z + ν)) (m * k))) := by
  refine le_trans (sep_bound X ν M N T U J γ ξ α β hJ hM hU hγ hξ hαs hα hβ) (le_of_eq ?_)
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma final_boundNS (E P1 P2 S1 S2 Cb L B C T x fa : ℝ) (J : ℕ)
    (hL1 : 1 ≤ L) (hx : 0 < x) (hfa : 1 ≤ fa) (hT : T = fa * x)
    (hLB1 : 1 ≤ L ^ B) (hJge : L ^ B ≤ (J : ℝ)) (hJT : (J : ℝ) ≤ T)
    (hsep : E ≤ L ^ C * (P1 + P2)) (hf1 : P1 ≤ S1) (hf2 : P2 ≤ S2)
    (hs1 : S1 ≤ Cb * Real.sqrt ((T / J + 1) * x) * L ^ (15 / 2 : ℝ))
    (hs2 : S2 ≤ Cb * Real.sqrt ((2 * T / (J + 1) + 1) * x) * L ^ (15 / 2 : ℝ)) :
    E ≤ 4 * fa * max Cb 0 * x * L ^ (C + 8 - B / 2) := by
  have hLpos : 0 < L := by linarith
  have hU : 0 ≤ L ^ C := Real.rpow_nonneg hLpos.le C
  have hL7 : 0 ≤ L ^ (15 / 2 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hLB0 : 0 < L ^ B := by linarith
  have hJpos : (0 : ℝ) < J := by linarith
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hCb0 : 0 ≤ max Cb 0 := le_max_right _ _
  have hfa0 : 0 ≤ fa := by linarith
  set s := L ^ (B / 2) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hLpos _
  have hss : s ^ 2 = L ^ B := by
    rw [sq, hsdef, ← Real.rpow_add hLpos]
    congr 1
    ring
  have hkey : ∀ H : ℝ, 0 ≤ H → H ≤ 2 * T / J → Real.sqrt ((H + 1) * x) ≤ 2 * fa * x / s := by
    intro H _hH0 hH
    have h1 : 1 ≤ T / J := by rw [le_div_iff₀ hJpos]; linarith
    have h2 : (H + 1) * x ≤ 3 * T / J * x := by
      have e3 : 3 * T / J = 2 * T / J + T / J := by ring
      exact mul_le_mul_of_nonneg_right (by linarith) hx.le
    have h3a : 3 * T / J * x ≤ 3 * T / L ^ B * x :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by linarith) hLB0 hJge) hx.le
    have h3b : 3 * T / L ^ B * x ≤ 4 * fa ^ 2 * x ^ 2 / L ^ B := by
      have h34 : 3 * fa ≤ 4 * fa ^ 2 := by nlinarith
      have hnum : 3 * (fa * x) * x ≤ 4 * fa ^ 2 * x ^ 2 := by
        calc 3 * (fa * x) * x = (3 * fa) * x ^ 2 := by ring
          _ ≤ 4 * fa ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right h34 (sq_nonneg x)
      calc 3 * T / L ^ B * x = 3 * (fa * x) * x / L ^ B := by rw [hT]; ring
        _ ≤ 4 * fa ^ 2 * x ^ 2 / L ^ B := div_le_div_of_nonneg_right hnum hLB0.le
    have e : (2 * fa * x / s) ^ 2 = 4 * fa ^ 2 * x ^ 2 / L ^ B := by
      rw [div_pow, hss]; ring
    calc Real.sqrt ((H + 1) * x) ≤ Real.sqrt ((2 * fa * x / s) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [e]; linarith
      _ = 2 * fa * x / s := Real.sqrt_sq (by positivity)
  have hH1 : T / J ≤ 2 * T / J := div_le_div_of_nonneg_right (by linarith) hJpos.le
  have hH2 : 2 * T / (J + 1) ≤ 2 * T / J :=
    div_le_div_of_nonneg_left (by linarith) hJpos (by linarith)
  have hS1 : S1 ≤ max Cb 0 * (2 * fa * x / s) * L ^ (15 / 2 : ℝ) := by
    refine hs1.trans (mul_le_mul_of_nonneg_right ?_ hL7)
    calc Cb * Real.sqrt ((T / J + 1) * x) ≤ max Cb 0 * Real.sqrt ((T / J + 1) * x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max Cb 0 * (2 * fa * x / s) :=
          mul_le_mul_of_nonneg_left (hkey _ (by positivity) hH1) hCb0
  have hS2 : S2 ≤ max Cb 0 * (2 * fa * x / s) * L ^ (15 / 2 : ℝ) := by
    refine hs2.trans (mul_le_mul_of_nonneg_right ?_ hL7)
    calc Cb * Real.sqrt ((2 * T / (J + 1) + 1) * x)
          ≤ max Cb 0 * Real.sqrt ((2 * T / (J + 1) + 1) * x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max Cb 0 * (2 * fa * x / s) :=
          mul_le_mul_of_nonneg_left (hkey _ (by positivity) hH2) hCb0
  have hpow : L ^ C * L ^ (15 / 2 : ℝ) / s = L ^ (C + 15 / 2 - B / 2) := by
    rw [hsdef, ← Real.rpow_add hLpos, ← Real.rpow_sub hLpos]
  have hpow2 : L ^ (C + 15 / 2 - B / 2) ≤ L ^ (C + 8 - B / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  calc E ≤ L ^ C * (P1 + P2) := hsep
    _ ≤ L ^ C * (max Cb 0 * (2 * fa * x / s) * L ^ (15 / 2 : ℝ) +
          max Cb 0 * (2 * fa * x / s) * L ^ (15 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hU
        linarith
    _ = 4 * fa * max Cb 0 * x * (L ^ C * L ^ (15 / 2 : ℝ) / s) := by ring
    _ = 4 * fa * max Cb 0 * x * L ^ (C + 15 / 2 - B / 2) := by rw [hpow]
    _ ≤ 4 * fa * max Cb 0 * x * L ^ (C + 8 - B / 2) := by
        apply mul_le_mul_of_nonneg_left hpow2
        positivity

/-- The scalar facts about the two end ranges: they satisfy every hypothesis of `ShortRange`, and `J ≤ T`. -/
lemma stripsNS (x L B T fa : ℝ) (J : ℕ) (hx1 : 1 ≤ x) (hfa : 1 ≤ fa) (hT : T = fa * x)
    (hLB1 : 1 ≤ L ^ B) (hJge : L ^ B ≤ (J : ℝ)) (hJlt : (J : ℝ) < L ^ B + 1)
    (h2 : 2 * L ^ B ≤ x ^ (1 / 4 : ℝ)) :
    (J : ℝ) ≤ T ∧
    (x ≤ T ∧ T ≤ 2 * fa * x ∧ 0 ≤ T / J ∧ T / J ≤ T) ∧
    (x ≤ 2 * T * J / (J + 1) ∧ 2 * T * J / (J + 1) ≤ 2 * fa * x ∧
      0 ≤ 2 * T / (J + 1) ∧ 2 * T / (J + 1) ≤ 2 * T * J / (J + 1)) := by
  have hJr : (1 : ℝ) ≤ J := le_trans hLB1 hJge
  have hJ1pos : (0 : ℝ) < J + 1 := by linarith
  have hTx : x ≤ T := by rw [hT]; nlinarith
  have hT0 : 0 ≤ T := by linarith
  have hcY : 2 * fa * x = 2 * T := by rw [hT]; ring
  have hx14 : x ^ (1 / 4 : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    simpa using this
  have hJT : (J : ℝ) ≤ T := by linarith
  refine ⟨hJT, ⟨hTx, by rw [hcY]; linarith, by positivity, div_le_self hT0 hJr⟩,
    ⟨?_, ?_, by positivity, ?_⟩⟩
  · rw [le_div_iff₀ hJ1pos]
    nlinarith
  · rw [hcY, div_le_iff₀ hJ1pos]
    nlinarith
  · apply div_le_div_of_nonneg_right _ hJ1pos.le
    nlinarith

/-! ## 7. The theorem -/

theorem cutoffNS_of (hSR : NoShiuPlan.ShortRange) : NoShiuPlan.CutOffNS := by
  intro c θ B C K0 fa hc _hθ0 _hθ1 hB hC hfa Cflat _hCflat ν _hν
  have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
  obtain ⟨Cb, xb, hb⟩ := hSR 1 ν (2 * fa) le_rfl (by linarith)
  obtain ⟨x1, hx1⟩ := eventually_two_logpow_le B
  refine ⟨4 * fa * max Cb 0, max (max xb (Real.exp 1)) x1, ?_⟩
  intro x hx X _hXK M N γ ξ α β hBand hM _hN hγ hξ hαs _hβs hα hβ
  have hxb : xb ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1' : x1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hxone : 1 ≤ x := le_trans he1 hxe
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log x := by linarith
  have hLB1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  have hJge : Real.log x ^ B ≤ (⌈Real.log x ^ B⌉₊ : ℝ) := Nat.le_ceil _
  have hJlt : (⌈Real.log x ^ B⌉₊ : ℝ) < Real.log x ^ B + 1 := Nat.ceil_lt_add_one (by linarith)
  have hJr : (1 : ℝ) ≤ ⌈Real.log x ^ B⌉₊ := le_trans hLB1 hJge
  have hJ1 : 1 ≤ ⌈Real.log x ^ B⌉₊ := by exact_mod_cast hJr
  have hU : 0 ≤ Real.log x ^ C := Real.rpow_nonneg hLpos.le C
  have hT0 : 0 ≤ (fa : ℝ) * x := by positivity
  obtain ⟨hJT, ⟨h11, h12, h13, h14⟩, ⟨h21, h22, h23, h24⟩⟩ :=
    stripsNS x (Real.log x) B ((fa : ℝ) * x) fa ⌈Real.log x ^ B⌉₊ hxone hfaR rfl hLB1 hJge hJlt
      (hx1 x hx1')
  have hs1 := hb x hxb c θ Cflat X hc hBand _ _ h11 h12 h13 h14
  have hs2 := hb x hxb c θ Cflat X hc hBand _ _ h21 h22 h23 h24
  simp only [Nat.cast_one, one_mul] at hs1 hs2
  have hf1 := fiber_bound1 ⌊2 * M⌋ ⌊2 * N⌋ ((fa : ℝ) * x) ((fa : ℝ) * x / ⌈Real.log x ^ B⌉₊) hT0
    (by positivity) (fun z => WX X (z + ν)) (fun z => WX_nonneg X (z + ν))
  have hf2 := fiber_bound1 ⌊2 * M⌋ ⌊2 * N⌋
    (2 * ((fa : ℝ) * x) * ⌈Real.log x ^ B⌉₊ / (⌈Real.log x ^ B⌉₊ + 1))
    (2 * ((fa : ℝ) * x) / (⌈Real.log x ^ B⌉₊ + 1)) (by positivity) (by positivity)
    (fun z => WX X (z + ν)) (fun z => WX_nonneg X (z + ν))
  have hsep := sep_bound2 X ν M N ((fa : ℝ) * x) (Real.log x ^ C) ⌈Real.log x ^ B⌉₊ γ ξ α β
    hJ1 hM hU hγ hξ hαs hα hβ
  exact final_boundNS _ _ _ _ _ Cb (Real.log x) B C ((fa : ℝ) * x) x fa ⌈Real.log x ^ B⌉₊
    hL1 hxpos hfaR rfl hLB1 hJge hJT hsep hf1 hf2 hs1 hs2

end NSCut1191
