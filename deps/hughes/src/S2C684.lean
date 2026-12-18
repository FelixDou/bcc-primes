import ZsPlan

/-!
# S2 from ClassBound and S2Arith (ZetaSum, the paper lines 1104-1107, 1117-1121; unit)

Decomposition check of the frozen plan `ZsPlan.lean` (sha256 `33304e10…`): the arrow
`ClassBound ∧ S2Arith → S2`, with `ClassBound` (n25) and `S2Arith` (n27) as hypotheses and nothing else.
`SparseCount` is the hypothesis of the target `S2 = SparseCount → S2Body` itself.
-/

namespace ZsS2C684

open ArcsMV ArcsZS ArcsZSPlan

/-- `ZAt` forces `C ≥ 0`: its instance with an empty sum (`a = N`, `b = 0`). -/
theorem C_nonneg_of_ZAt' {cz Cz x1 : ℝ} (hZ : ZAt (1 / 6) 2 cz Cz x1) : 0 ≤ Cz := by
  unfold ArcsZS.ZAt at hZ
  have hx1 : x1 ≤ max x1 1 := le_max_left _ _
  have hx : (1 : ℝ) ≤ max x1 1 := le_max_right _ _
  have hNpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hu1 : (1 : ℝ) ≤ |(1 : ℝ)| := by simp
  have hux : |(1 : ℝ)| ≤ (max x1 1) ^ (2 : ℝ) := by
    rw [abs_one]; exact Real.one_le_rpow hx (by norm_num)
  have h := hZ (max x1 1) hx1 ((max x1 1) ^ (1 / 6 : ℝ)) 1 ((max x1 1) ^ (1 / 6 : ℝ)) 0 le_rfl hu1 hux
    le_rfl (by linarith)
  have hempty : Finset.Icc ⌈(max x1 1) ^ (1 / 6 : ℝ)⌉₊ ⌊(0 : ℝ)⌋₊ = ∅ := by
    rw [Nat.floor_zero]
    apply Finset.Icc_eq_empty_of_lt
    exact Nat.ceil_pos.mpr hNpos
  rw [hempty, Finset.sum_empty, norm_zero, abs_one, div_one] at h
  have hpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz) := by
    have := Real.rpow_nonneg hNpos.le (1 - cz)
    linarith
  by_contra hneg
  replace hneg : Cz < 0 := lt_of_not_ge hneg
  have : Cz * ((max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz)) < 0 :=
    mul_neg_of_neg_of_pos hneg hpos
  linarith

/-- `∑_{k ≤ 2N'} |β_k|² ≤ (N' + 1) M²` when `β` lives on `N' < k ≤ 2N'` and `|β_k| ≤ M`. -/
theorem beta_sum_le {N' Mb : ℝ} (hN0 : 0 < N') {β : ℕ → ℂ}
    (hβ : ∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') (hβb : ∀ k : ℕ, ‖β k‖ ≤ Mb) :
    ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ (N' + 1) * Mb ^ 2 := by
  have hsub : Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊ ⊆ Finset.Icc 1 ⌊2 * N'⌋₊ := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hzero : ∀ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, k ∉ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊ → ‖β k‖ ^ 2 = 0 := by
    intro k hk hkK
    have hb : β k = 0 := by
      by_contra hne
      apply hkK
      have h1 := (hβ k hne).1
      have h2 : ⌊N'⌋₊ < k := (Nat.floor_lt hN0.le).mpr h1
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    rw [hb, norm_zero]
    norm_num
  rw [← Finset.sum_subset hsub hzero]
  have hcard : (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) ≤ N' + 1 := by
    rw [Nat.card_Icc]
    have h1 : (⌊2 * N'⌋₊ : ℝ) ≤ 2 * N' := Nat.floor_le (by linarith)
    have h2 : N' < (⌊N'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N'
    rcases le_or_gt (⌊N'⌋₊ + 1) (⌊2 * N'⌋₊ + 1) with hle | hlt
    · rw [Nat.cast_sub hle]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le hlt.le]
      simp only [CharP.cast_eq_zero]
      linarith
  have hM0 : 0 ≤ Mb := le_trans (norm_nonneg _) (hβb 0)
  calc ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, Mb ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        have := hβb k
        gcongr
    _ = (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) * Mb ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N' + 1) * Mb ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **S2 from ClassBound and S2Arith** (lines 1104-1107, 1117-1121). -/
theorem s2_of (h1 : ArcsZSPlan.ClassBound) (h2 : ArcsZSPlan.S2Arith) : ArcsZS.S2 := by
  intro hSC cz Cz x1 hcz hZ As B ϑ Cb Cflat cX hAs hB hϑ hϑ1 hCb hcX hCf hCf6
  have hCz : 0 ≤ Cz := C_nonneg_of_ZAt' hZ
  unfold ArcsMV.SparseCount at hSC
  unfold ArcsZSPlan.S2Arith at h2
  unfold ArcsZSPlan.ClassBound at h1
  obtain ⟨xS, hxS⟩ := hSC As B ϑ Cflat cX hAs hB hϑ hϑ1 hCf hcX
  obtain ⟨K0, xA, hxA⟩ := h2 cz Cz As B Cb Cflat cX hcz hCz hAs hB hCb hcX hCf hCf6
  refine ⟨K0, max (max xS xA) x1, ?_⟩
  intro x hx X P u N' Pset v β S τ hX0 hXc hP1 hP2 hPset hv hN hβ hβb hSw hτ
  have hxS' : xS ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxA' : xA ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1' : x1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx1, hRx, hfin⟩ := hxA x hxA'
  -- SparseCount: `|S| ≤ exp((2As+2)L/Cflat)`
  have hcard := hxS x hxS' X P u Pset v S hX0 hXc hP1 hP2 hPset hv hSw
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hN1 : 1 ≤ N' := le_trans (Real.one_le_rpow hx1 (by norm_num)) hN
  have hN0 : 0 < N' := by linarith
  have hLB : 0 ≤ Real.log x ^ B := Real.rpow_nonneg hL0 _
  have hR0 : 0 ≤ cX * x * Real.log x ^ B + 1 := by
    have : 0 ≤ cX * x * Real.log x ^ B := by positivity
    linarith
  -- every `n ∈ S` has `|n| ≤ R := cX x L^B + 1` (from its witness `t`)
  have hSR : ∀ n ∈ S, |(n : ℝ)| ≤ cX * x * Real.log x ^ B + 1 := by
    intro n hn
    obtain ⟨t, ht1, ht2, ht3, -⟩ := hSw n hn
    have : X * Real.log x ^ B ≤ cX * x * Real.log x ^ B := mul_le_mul_of_nonneg_right hXc hLB
    rw [abs_le] at ht3 ⊢
    constructor <;> linarith [ht3.1, ht3.2]
  -- `∑_k |β_k|² ≤ (N' + 1) L^{2Cb}`
  have hpow : (Real.log x ^ Cb) ^ 2 = Real.log x ^ (2 * Cb) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num [mul_comm]
  have hBsum : ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ (N' + 1) * Real.log x ^ (2 * Cb) := by
    rw [← hpow]
    exact beta_sum_le hN0 hβ hβb
  have hBsum0 : 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hlog : 0 ≤ Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) := Real.log_nonneg (by linarith)
  have hrp : 0 ≤ N' ^ (1 - cz) := Real.rpow_nonneg hN0.le _
  have hbr0 : 0 ≤ (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
      Cz * (S.card : ℝ) * N' ^ (1 - cz) := by
    have : 0 ≤ Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) := by positivity
    have : 0 ≤ Cz * (S.card : ℝ) * N' ^ (1 - cz) := by positivity
    linarith
  -- one residue class mod 3
  have hclass : ∀ r ∈ Finset.Ico (0 : ℤ) 3,
      ∑ n ∈ S.filter (fun n => n % 3 = r), ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 ≤
        ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := by
    intro r _
    have hAS : S.filter (fun n => n % 3 = r) ⊆ S := Finset.filter_subset _ _
    have hCBr := h1 cz Cz x1 hZ x N' (cX * x * Real.log x ^ B + 1) β (S.filter (fun n => n % 3 = r)) τ
      hx1' hx1 hN hR0 hRx hβ
      (fun m hm => hSR m (hAS hm))
      (fun m hm m' hm' hne => by
        rw [Finset.mem_filter] at hm hm'
        rw [le_abs]
        omega)
      (fun m hm => hτ m (hAS hm))
    refine le_trans hCBr (mul_le_mul_of_nonneg_right ?_ hBsum0)
    have hcA : ((S.filter (fun n => n % 3 = r)).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card hAS
    have : Cz * ((S.filter (fun n => n % 3 = r)).card : ℝ) * N' ^ (1 - cz) ≤
        Cz * (S.card : ℝ) * N' ^ (1 - cz) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcA hCz) hrp
    linarith
  -- sum over the three classes
  have hsplit : ∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 =
      ∑ r ∈ Finset.Ico (0 : ℤ) 3, ∑ n ∈ S.filter (fun n => n % 3 = r), ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 := by
    symm
    apply Finset.sum_fiberwise_of_maps_to (g := fun n : ℤ => n % 3)
    intro n _
    rw [Finset.mem_Ico]
    omega
  have htot : ∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 ≤
      3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) := by
    rw [hsplit]
    calc _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) 3,
          ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
            Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
          Finset.sum_le_sum hclass
      _ = 3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
            Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2) := by
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
          norm_num
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hBsum hbr0
  -- the normalisation `N'^{-1}`
  have hnorm : ∑ n ∈ S, ‖((N' : ℂ))⁻¹ * dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 =
      (∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) / N' ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
    field_simp
  have hfin' := hfin N' (S.card : ℝ) hN (Nat.cast_nonneg _) hcard
  rw [hnorm]
  calc (∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) / N' ^ 2
      ≤ 3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) / N' ^ 2 := by
        apply div_le_div_of_nonneg_right htot (by positivity)
    _ ≤ K0 * Real.log x ^ (2 * Cb + 1) := hfin'

end ZsS2C684
