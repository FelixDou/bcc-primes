import ZsPlan

/-!
# ClassBound from Dual and Sep (ZetaSum, the paper lines 1117-1121; unit)

Decomposition check of the frozen plan `ZsPlan.lean` (sha256 `33304e10…`): the arrow
`Dual ∧ Sep → ClassBound`, with `Dual` (n15) and `Sep` (n24) as hypotheses and nothing else.
-/

namespace ZsCB684

open ArcsMV ArcsZS ArcsZSPlan

/-- `ZAt` forces `C ≥ 0`: its instance with an empty sum (`a = N`, `b = 0`). -/
theorem C_nonneg_of_ZAt {cz Cz x1 : ℝ} (hZ : ZAt (1 / 6) 2 cz Cz x1) : 0 ≤ Cz := by
  unfold ZAt at hZ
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

/-- The support of `β`: `{k : N' < k ≤ 2N'} = Icc (⌊N'⌋₊ + 1) ⌊2N'⌋₊` has at most `N' + 1` elements. -/
theorem card_support_le {N' : ℝ} (hN0 : 0 < N') :
    (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) ≤ N' + 1 := by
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

/-- `dpoly ⌊2N'⌋₊ β s` is the sum over the support of `β`. -/
theorem dpoly_eq_support {N' : ℝ} (hN0 : 0 < N') {β : ℕ → ℂ}
    (hβ : ∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') (s : ℝ) :
    dpoly ⌊2 * N'⌋₊ β s =
      ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, β k * (k : ℂ) ^ ((s : ℂ) * Complex.I) := by
  unfold dpoly
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk hkK
    have hb : β k = 0 := by
      by_contra hne
      apply hkK
      have h1 := (hβ k hne).1
      have h2 : ⌊N'⌋₊ < k := (Nat.floor_lt hN0.le).mpr h1
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    rw [hb, zero_mul]

/-- The sum of `|β_k|²` over the support is at most the sum over `Icc 1 ⌊2N'⌋₊`. -/
theorem sum_support_le {N' : ℝ} (β : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro _ _ _
    positivity

/-- Two points of a `3`-separated class with `|m| ≤ R`: `2 ≤ |t_i - t_j| ≤ 2R + 1`. -/
theorem sep_bounds {A : Finset ℤ} {t : ℤ → ℝ} {R : ℝ}
    (hAR : ∀ m ∈ A, |(m : ℝ)| ≤ R)
    (hA3 : ∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|)
    (ht : ∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1)
    {i j : ℤ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    2 ≤ |t i - t j| ∧ |t i - t j| ≤ 2 * R + 1 := by
  have h3 := hA3 i hi j hj hij
  obtain ⟨ti1, ti2⟩ := ht i hi
  obtain ⟨tj1, tj2⟩ := ht j hj
  have hiR := hAR i hi
  have hjR := hAR j hj
  rw [abs_le] at hiR hjR
  constructor
  · rcases le_abs.mp h3 with h | h
    · have h' : (3 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by exact_mod_cast h
      exact le_abs.mpr (Or.inl (by linarith))
    · have h' : (3 : ℝ) ≤ -((i : ℝ) - (j : ℝ)) := by exact_mod_cast h
      exact le_abs.mpr (Or.inr (by linarith))
  · rw [abs_le]
    constructor <;> linarith

/-- **ClassBound from Dual and Sep** (lines 1117-1121, one residue class). -/
theorem classBound_of (h1 : ArcsZSPlan.Dual) (h2 : ArcsZSPlan.Sep) : ArcsZSPlan.ClassBound := by
  intro cz Cz x1 hZ x N' R β A t hx1 hx hN hR hRx hβ hAR hA3 ht
  have hCz : 0 ≤ Cz := C_nonneg_of_ZAt hZ
  have hN1 : 1 ≤ N' := le_trans (Real.one_le_rpow hx (by norm_num)) hN
  have hN0 : 0 < N' := by linarith
  unfold ArcsZS.ZAt at hZ
  unfold ArcsZSPlan.Dual at h1
  unfold ArcsZSPlan.Sep at h2
  have hlog : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
  have hrp : 0 ≤ N' ^ (1 - cz) := Real.rpow_nonneg hN0.le _
  have hM0 : 0 ≤ (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) +
      Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
    have : 0 ≤ Cz * N' * (3 * (1 + Real.log (2 * R + 1))) := by positivity
    have : 0 ≤ Cz * (A.card : ℝ) * N' ^ (1 - cz) := by positivity
    linarith
  -- row sums of `G_{i,j} = ∑_{k ∈ K} k^{i(t_i - t_j)}`
  have hrow : ∀ i ∈ A, ∑ j ∈ A, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
      (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
      (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
    intro i hi
    rw [← Finset.add_sum_erase A _ hi]
    -- the diagonal term: `G_{i,i} = card K ≤ N' + 1`
    have hdiag : ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t i : ℝ) : ℂ) * Complex.I)‖ ≤ N' + 1 := by
      simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Complex.norm_natCast]
      exact card_support_le hN0
    -- the off-diagonal terms, by `ZAt` at `N = N'`, `u = t_i - t_j`, `a = ⌊N'⌋₊ + 1`, `b = 2N'`
    have hoff : ∀ j ∈ A.erase i, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
        Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) := by
      intro j hj
      obtain ⟨hji, hjA⟩ := Finset.mem_erase.mp hj
      obtain ⟨hu2, huR⟩ := sep_bounds hAR hA3 ht hi hjA (Ne.symm hji)
      have hZ' := hZ x hx1 N' (t i - t j) ((⌊N'⌋₊ + 1 : ℕ) : ℝ) (2 * N') hN (by linarith)
        (by linarith) (by push_cast; exact (Nat.lt_floor_add_one N').le) le_rfl
      rw [Nat.ceil_natCast] at hZ'
      rw [mul_one_div]
      exact hZ'
    have e1 : ∑ j ∈ A.erase i, Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) =
        Cz * N' * ∑ j ∈ A.erase i, 1 / |t i - t j| + Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) := by
      rw [Finset.mul_sum]
      have : Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) = ∑ j ∈ A.erase i, Cz * N' ^ (1 - cz) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [this, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hSep := h2 A t R i hi ht hA3 hAR
    have hcard : ((A.erase i).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_erase_le
    have hoffsum : ∑ j ∈ A.erase i, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
        Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
      calc _ ≤ ∑ j ∈ A.erase i, Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) := Finset.sum_le_sum hoff
        _ = Cz * N' * ∑ j ∈ A.erase i, 1 / |t i - t j| + Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) := e1
        _ ≤ Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hSep (by positivity)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hCz) hrp
    linarith
  have hD := h1 A t (Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊) β
    ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz))
    (fun k hk => by simp only [Finset.mem_Icc] at hk; omega) hM0 hrow
  calc ∑ m ∈ A, ‖dpoly ⌊2 * N'⌋₊ β (t m)‖ ^ 2
      = ∑ m ∈ A, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, β k * (k : ℂ) ^ ((t m : ℂ) * Complex.I)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro m _
        rw [dpoly_eq_support hN0 hβ]
    _ ≤ ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := hD
    _ ≤ ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_support_le β) hM0

end ZsCB684
