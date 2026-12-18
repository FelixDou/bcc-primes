import RoughPlan

/-!
# UProdTruncP931: `RoughPlan.UProdTrunc` (n40) from `RoughPlan.UProd` (n39) and
`RoughPlan.UMass` (n29)

Theorem `P931T.uprodtrunc_of : RoughPlan.UProd → RoughPlan.UMass → RoughPlan.UProdTrunc`, with
`C = max C₁ C₂` (`C₁` from `UProd`, `C₂` from the first part of `UMass`).

With `S = ∑_{1 ≤ v ≤ ⌊W⌋₊} u v`, `T = cZ Z * R = ∑ u` (UProd (ii)) and `σ = 1/(2 log Z)`:
for `n > ⌊W⌋₊`, `|∑_{v < n} u v - S| ≤ ∑_{⌊W⌋₊ < v < n} |u v| ≤ W^{-σ} ∑_{1 ≤ v ≤ n} |u v| v^σ
≤ W^{-σ} C₂ log Z` (every `v > ⌊W⌋₊` has `v > W`; UMass for the truncation `n`), so in the limit
`|T - S| ≤ C₂ log Z W^{-σ}`; and `|T - cZ| = cZ |R - 1| ≤ C₁ cZ (1 + log N)/Z` (UProd (iii)).
-/

open Finset Filter Topology

namespace P931T

lemma cZ_pos (Z : ℝ) : 0 < Rough.cZ Z := by
  unfold Rough.cZ
  apply prod_pos
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  apply div_pos <;> linarith

/-- `RoughPlan.UProdTrunc` from `RoughPlan.UProd` and `RoughPlan.UMass`. -/
theorem uprodtrunc_of (h1 : RoughPlan.UProd) (h2 : RoughPlan.UMass) : RoughPlan.UProdTrunc := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 C2, fun Z hZ N hN hNZ W hW => ?_⟩
  obtain ⟨R, -, hsum, hR⟩ := hC1 Z N hN
  have hR' := hR hZ hNZ
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := (Real.le_log_iff_exp_le hZpos).mpr hZ
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hcZ := cZ_pos Z
  have hu0 : RoughPlan.u Z N 0 = 0 := by simp [RoughPlan.u]
  set σ : ℝ := 1 / (2 * Real.log Z) with hσdef
  have hσ : 0 < σ := by
    rw [hσdef]
    apply div_pos one_pos
    linarith
  have hWpos : 0 < W := by linarith
  have hWσ : 0 < W ^ (-σ) := Real.rpow_pos_of_pos hWpos _
  set k : ℕ := ⌊W⌋₊ with hk
  set S : ℝ := ∑ v ∈ Icc 1 k, RoughPlan.u Z N v with hS
  -- the tail of the series beyond `⌊W⌋₊`
  have htail : |Rough.cZ Z * R - S| ≤ C2 * Real.log Z * W ^ (-σ) := by
    have hT := hsum.tendsto_sum_nat
    have hT2 : Tendsto (fun n : ℕ => |∑ i ∈ range n, RoughPlan.u Z N i - S|) atTop
        (𝓝 |Rough.cZ Z * R - S|) := (hT.sub_const S).abs
    refine le_of_tendsto hT2 ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hsplit : ∑ i ∈ range n, RoughPlan.u Z N i =
        S + ∑ i ∈ Ico (k + 1) n, RoughPlan.u Z N i := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (k + 1)) hn,
        sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1), hu0, zero_add, hS,
        Ico_add_one_right_eq_Icc]
    rw [hsplit, add_sub_cancel_left]
    calc |∑ i ∈ Ico (k + 1) n, RoughPlan.u Z N i|
        ≤ ∑ i ∈ Ico (k + 1) n, |RoughPlan.u Z N i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico (k + 1) n, |RoughPlan.u Z N i| * (i : ℝ) ^ σ * W ^ (-σ) := by
          refine sum_le_sum fun i hi => ?_
          have hi1 : k + 1 ≤ i := (mem_Ico.mp hi).1
          have hWi : W ≤ (i : ℝ) := by
            have h3 := Nat.lt_floor_add_one W
            have h4 : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
            push_cast at h4
            linarith
          have hpow : W ^ σ ≤ (i : ℝ) ^ σ := Real.rpow_le_rpow hWpos.le hWi hσ.le
          have hWσ' : 0 < W ^ σ := Real.rpow_pos_of_pos hWpos _
          have h1 : 1 ≤ (i : ℝ) ^ σ * W ^ (-σ) := by
            rw [Real.rpow_neg hWpos.le, le_mul_inv_iff₀ hWσ', one_mul]
            exact hpow
          calc |RoughPlan.u Z N i| = |RoughPlan.u Z N i| * 1 := (mul_one _).symm
            _ ≤ |RoughPlan.u Z N i| * ((i : ℝ) ^ σ * W ^ (-σ)) :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = |RoughPlan.u Z N i| * (i : ℝ) ^ σ * W ^ (-σ) := by ring
      _ = (∑ i ∈ Ico (k + 1) n, |RoughPlan.u Z N i| * (i : ℝ) ^ σ) * W ^ (-σ) := by
          rw [sum_mul]
      _ ≤ (∑ i ∈ Icc 1 n, |RoughPlan.u Z N i| * (i : ℝ) ^ σ) * W ^ (-σ) := by
          apply mul_le_mul_of_nonneg_right _ hWσ.le
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi
            rw [mem_Ico] at hi
            rw [mem_Icc]
            omega
          · intro i _ _
            exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (C2 * Real.log Z) * W ^ (-σ) := by
          apply mul_le_mul_of_nonneg_right _ hWσ.le
          exact (hC2 Z hZ N hN hNZ n).1
      _ = C2 * Real.log Z * W ^ (-σ) := rfl
  -- the product
  have hmid : |Rough.cZ Z * R - Rough.cZ Z| ≤ C1 * ((1 + Real.log N) / Z) * Rough.cZ Z := by
    have e1 : Rough.cZ Z * R - Rough.cZ Z = Rough.cZ Z * (R - 1) := by ring
    rw [e1, abs_mul, abs_of_pos hcZ]
    calc Rough.cZ Z * |R - 1| ≤ Rough.cZ Z * (C1 * (1 + Real.log N) / Z) :=
          mul_le_mul_of_nonneg_left hR' hcZ.le
      _ = C1 * ((1 + Real.log N) / Z) * Rough.cZ Z := by ring
  have hX : 0 ≤ (1 + Real.log N) / Z * Rough.cZ Z :=
    mul_nonneg (div_nonneg (by linarith) hZpos.le) hcZ.le
  have hY : 0 ≤ Real.log Z * W ^ (-σ) := mul_nonneg (by linarith) hWσ.le
  have hC1le : C1 * ((1 + Real.log N) / Z) * Rough.cZ Z ≤
      max C1 C2 * ((1 + Real.log N) / Z) * Rough.cZ Z := by
    have := mul_le_mul_of_nonneg_right (le_max_left C1 C2) hX
    simpa only [mul_assoc] using this
  have hC2le : C2 * Real.log Z * W ^ (-σ) ≤ max C1 C2 * Real.log Z * W ^ (-σ) := by
    have := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hY
    simpa only [mul_assoc] using this
  calc |S - Rough.cZ Z| = |(S - Rough.cZ Z * R) + (Rough.cZ Z * R - Rough.cZ Z)| := by
        ring_nf
    _ ≤ |S - Rough.cZ Z * R| + |Rough.cZ Z * R - Rough.cZ Z| := abs_add_le _ _
    _ = |Rough.cZ Z * R - S| + |Rough.cZ Z * R - Rough.cZ Z| := by rw [abs_sub_comm]
    _ ≤ C2 * Real.log Z * W ^ (-σ) + C1 * ((1 + Real.log N) / Z) * Rough.cZ Z :=
        add_le_add htail hmid
    _ ≤ max C1 C2 * ((1 + Real.log N) / Z) * Rough.cZ Z + max C1 C2 * Real.log Z * W ^ (-σ) := by
        linarith

end P931T
