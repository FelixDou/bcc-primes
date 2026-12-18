import RootEdgeRegionGrid487

/-! unit, module 1 of 4: generic real/finite lemmas for the RegionGrid proof.
No frozen definition is restated; this file only adds new lemmas. -/

namespace RG534

open Finset

/-- The naturals below `N` lying in the real window `[lo, hi]` number at most `hi - lo + 1`. -/
theorem card_window (N : ℕ) (lo hi : ℝ) (h : lo ≤ hi + 1) :
    ((((Finset.range N).filter (fun k : ℕ => lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi)).card : ℕ) : ℝ)
      ≤ hi - lo + 1 := by
  classical
  set S := (Finset.range N).filter (fun k : ℕ => lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi) with hS
  have hsub : S.map (Nat.castEmbedding (R := ℤ)) ⊆ Finset.Icc ⌈lo⌉ ⌊hi⌋ := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hS, Finset.mem_filter] at hk
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [Int.ceil_le]
      simpa using hk.2.1
    · rw [Int.le_floor]
      simpa using hk.2.2
  have hc : S.card ≤ (⌊hi⌋ + 1 - ⌈lo⌉).toNat := by
    rw [← Int.card_Icc, ← Finset.card_map (Nat.castEmbedding (R := ℤ))]
    exact Finset.card_le_card hsub
  have hreal : ((S.card : ℕ) : ℝ) ≤ (((⌊hi⌋ + 1 - ⌈lo⌉).toNat : ℕ) : ℝ) := by
    exact_mod_cast hc
  rcases le_or_gt 0 (⌊hi⌋ + 1 - ⌈lo⌉) with h0 | h0
  · have e : (((⌊hi⌋ + 1 - ⌈lo⌉).toNat : ℕ) : ℝ) = ((⌊hi⌋ + 1 - ⌈lo⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [e] at hreal
    push_cast at hreal
    have h1 := Int.floor_le hi
    have h2 := Int.le_ceil lo
    linarith
  · have e : (⌊hi⌋ + 1 - ⌈lo⌉).toNat = 0 := Int.toNat_eq_zero.mpr h0.le
    rw [e] at hreal
    simp only [Nat.cast_zero] at hreal
    linarith

/-- Index of `x` in the partition of `[lo, lo + M/n]` into `M` pieces of length `1/n`;
points at or beyond the top go to the last piece. -/
noncomputable def gidx (lo n : ℝ) (M : ℕ) (x : ℝ) : ℕ := min ⌊(x - lo) * n⌋₊ (M - 1)

/-- Piece `j` of the partition of the interval `S` (between `[lo, hi)` and `[lo, hi]`). -/
def gset (S : Set ℝ) (lo n : ℝ) (M : ℕ) (j : ℕ) : Set ℝ := {x | x ∈ S ∧ gidx lo n M x = j}

section part
variable {S : Set ℝ} {lo n : ℝ} {M : ℕ}

theorem gset_Ioo (hn : 0 < n) (hS : Set.Ico lo (lo + (M : ℝ) / n) ⊆ S) {j : ℕ} (hj : j < M) :
    Set.Ioo (lo + (j : ℝ) / n) (lo + ((j : ℝ) + 1) / n) ⊆ gset S lo n M j := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hjM : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨hS ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ (j : ℝ) / n := div_nonneg hj0 hn.le
    linarith
  · have : ((j : ℝ) + 1) / n ≤ (M : ℝ) / n := by gcongr
    linarith
  · have e1 : (j : ℝ) < (x - lo) * n := (div_lt_iff₀ hn).mp (by linarith)
    have e2 : (x - lo) * n < (j : ℝ) + 1 := (lt_div_iff₀ hn).mp (by linarith)
    have hfl : ⌊(x - lo) * n⌋₊ = j := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨e1.le, e2⟩
    show min ⌊(x - lo) * n⌋₊ (M - 1) = j
    rw [hfl]
    omega

theorem gset_Icc (hn : 0 < n) (hM : 1 ≤ M) (hS : S ⊆ Set.Icc lo (lo + (M : ℝ) / n)) {j : ℕ}
    {x : ℝ} (hx : x ∈ gset S lo n M j) :
    x ∈ Set.Icc (lo + (j : ℝ) / n) (lo + ((j : ℝ) + 1) / n) := by
  obtain ⟨hxS, hidx⟩ := hx
  have hidx' : min ⌊(x - lo) * n⌋₊ (M - 1) = j := hidx
  obtain ⟨h1, h2⟩ := hS hxS
  have hpos : 0 ≤ (x - lo) * n := mul_nonneg (by linarith) hn.le
  have hjf : j ≤ ⌊(x - lo) * n⌋₊ := by omega
  have hfle : ((⌊(x - lo) * n⌋₊ : ℕ) : ℝ) ≤ (x - lo) * n := Nat.floor_le hpos
  have hflt : (x - lo) * n < ((⌊(x - lo) * n⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have h3 : (j : ℝ) ≤ (x - lo) * n := le_trans (by exact_mod_cast hjf) hfle
    have : (j : ℝ) / n ≤ x - lo := by rw [div_le_iff₀ hn]; exact h3
    linarith
  · by_cases hc : ⌊(x - lo) * n⌋₊ ≤ M - 1
    · have hjeq : ⌊(x - lo) * n⌋₊ = j := by omega
      have h4 : (x - lo) * n < (j : ℝ) + 1 := by rw [← hjeq]; exact hflt
      have : x - lo ≤ ((j : ℝ) + 1) / n := by rw [le_div_iff₀ hn]; exact h4.le
      linarith
    · have hjeq : j + 1 = M := by omega
      have : (j : ℝ) + 1 = M := by exact_mod_cast hjeq
      rw [this]
      exact h2

theorem gset_disjoint {j j' : ℕ} (h : j ≠ j') :
    Disjoint (gset S lo n M j) (gset S lo n M j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact h (hx.2.symm.trans hx'.2)

theorem gset_sub {j : ℕ} : gset S lo n M j ⊆ S := fun _ hx => hx.1

theorem gset_mem_idx (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ S) :
    x ∈ gset S lo n M (gidx lo n M x) ∧ gidx lo n M x < M := by
  refine ⟨⟨hx, rfl⟩, ?_⟩
  show min ⌊(x - lo) * n⌋₊ (M - 1) < M
  omega

theorem gset_corner (hn : 0 < n) (hS : Set.Ico lo (lo + (M : ℝ) / n) ⊆ S) {j : ℕ} (hj : j < M) :
    lo + (j : ℝ) / n ∈ gset S lo n M j := by
  refine ⟨hS ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ (j : ℝ) / n := div_nonneg (Nat.cast_nonneg j) hn.le
    linarith
  · have h1 : (j : ℝ) < M := by exact_mod_cast hj
    have : (j : ℝ) / n < (M : ℝ) / n := by gcongr
    linarith
  · show min ⌊(lo + (j : ℝ) / n - lo) * n⌋₊ (M - 1) = j
    have e : (lo + (j : ℝ) / n - lo) * n = (j : ℝ) := by
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hn.ne']
    rw [e, Nat.floor_natCast]
    omega

end part

/-- A set between `Ioo a b` and `Icc a b` is measurable. -/
theorem measurable_between {a b : ℝ} {I : Set ℝ} (h1 : Set.Ioo a b ⊆ I)
    (h2 : I ⊆ Set.Icc a b) : MeasurableSet I := by
  have e : I = Set.Ioo a b ∪ (I ∩ {a, b}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxa, hxb⟩ := h2 hx
      rcases eq_or_lt_of_le hxa with h | h
      · right
        refine ⟨hx, ?_⟩
        rw [Set.mem_insert_iff]
        left
        exact h.symm
      · rcases eq_or_lt_of_le hxb with h' | h'
        · right
          refine ⟨hx, ?_⟩
          rw [Set.mem_insert_iff, Set.mem_singleton_iff]
          right
          exact h'
        · left
          exact ⟨h, h'⟩
    · rintro (hx | hx)
      · exact h1 hx
      · exact hx.1
  rw [e]
  exact measurableSet_Ioo.union
    ((((Set.finite_singleton b).insert a).subset Set.inter_subset_right).measurableSet)

/-- Counting a predicate on a triple product of ranges by its fibres in the last coordinate. -/
theorem card_filter_prod3 (M1 M2 M3 c : ℕ) (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P]
    (h : ∀ i < M1, ∀ j < M2, ((Finset.range M3).filter (fun k => P (i, j, k))).card ≤ c) :
    ((Finset.range M1 ×ˢ (Finset.range M2 ×ˢ Finset.range M3)).filter P).card
      ≤ M1 * M2 * c := by
  rw [Finset.card_filter, Finset.sum_product]
  calc ∑ i ∈ Finset.range M1, ∑ y ∈ Finset.range M2 ×ˢ Finset.range M3,
          (if P (i, y) then 1 else 0)
      = ∑ i ∈ Finset.range M1, ∑ j ∈ Finset.range M2,
          ((Finset.range M3).filter (fun k => P (i, j, k))).card := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.card_filter]
    _ ≤ ∑ i ∈ Finset.range M1, ∑ j ∈ Finset.range M2, c := by
        refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
        exact h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    _ = M1 * M2 * c := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- If `m r ≤ g` and `¬ m r' ≤ g'` with `r, r'` in the closed slab `[k/n, (k+1)/n]` and
`g, g'` within `L/n` of `g0`, then `k` lies in a window of length `2L + 1` around `n g0/m`. -/
theorem amb_window {m g0 L n r r' g g' : ℝ} {k : ℕ} (hm : 1 ≤ |m|) (hn : 0 < n)
    (hr : r ∈ Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n))
    (hr' : r' ∈ Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n))
    (hg : |g - g0| ≤ L / n) (hg' : |g' - g0| ≤ L / n)
    (h1 : m * r ≤ g) (h2 : ¬ (m * r' ≤ g')) :
    n * (g0 / m) - L - 1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ n * (g0 / m) + L := by
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, abs_zero] at hm
    linarith
  have hdiv : ∀ u : ℝ, |u - g0| ≤ L / n → |u / m - g0 / m| ≤ L / n := by
    intro u hu
    rw [← sub_div, abs_div]
    exact le_trans (div_le_self (abs_nonneg _) hm) hu
  have hA := hdiv g hg
  have hB := hdiv g' hg'
  rw [abs_sub_le_iff] at hA hB
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hr1', hr2'⟩ := hr'
  have h2' : g' < m * r' := lt_of_not_ge h2
  have key : (k : ℝ) / n ≤ g0 / m + L / n ∧ g0 / m - L / n ≤ ((k : ℝ) + 1) / n := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have e1 : g / m ≤ r := by
        rw [div_le_iff_of_neg hneg]
        linarith [mul_comm r m]
      have e2 : r' < g' / m := by
        rw [lt_div_iff_of_neg hneg]
        linarith [mul_comm r' m]
      constructor <;> linarith
    · have e1 : r ≤ g / m := by
        rw [le_div_iff₀ hpos]
        linarith [mul_comm r m]
      have e2 : g' / m < r' := by
        rw [div_lt_iff₀ hpos]
        linarith [mul_comm r' m]
      constructor <;> linarith
  obtain ⟨k1, k2⟩ := key
  have hn0 : n ≠ 0 := hn.ne'
  constructor
  · have h3 : n * (g0 / m - L / n) ≤ n * (((k : ℝ) + 1) / n) :=
      mul_le_mul_of_nonneg_left k2 hn.le
    have e3 : n * (g0 / m - L / n) = n * (g0 / m) - L := by
      rw [mul_sub, mul_div_cancel₀ _ hn0]
    have e4 : n * (((k : ℝ) + 1) / n) = (k : ℝ) + 1 := mul_div_cancel₀ _ hn0
    linarith
  · have h3 : n * ((k : ℝ) / n) ≤ n * (g0 / m + L / n) := mul_le_mul_of_nonneg_left k1 hn.le
    have e3 : n * (g0 / m + L / n) = n * (g0 / m) + L := by
      rw [mul_add, mul_div_cancel₀ _ hn0]
    have e4 : n * ((k : ℝ) / n) = (k : ℝ) := mul_div_cancel₀ _ hn0
    linarith

/-- `|1/x - 1/y| ≤ |x - y|` for `x, y ≥ 1`. -/
theorem abs_inv_sub_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : |1 / x - 1 / y| ≤ |x - y| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [div_sub_div _ _ hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0)]
  have hxy : 1 ≤ x * y := by nlinarith
  calc |1 * y - x * 1| / (x * y) ≤ |1 * y - x * 1| := div_le_self (abs_nonneg _) hxy
    _ = |x - y| := by
        simp only [one_mul, mul_one]
        exact abs_sub_comm y x

end RG534
