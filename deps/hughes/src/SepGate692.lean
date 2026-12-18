import ZsPlan

/-!
# Proof of `ArcsZSPlan.Sep` (the paper line 1121; node n24)

For `m ∈ A`, `m ≠ n`: `|n - m| ≥ 3` (integers), so `|t n - t m| ≥ |n - m| - 1 ≥ (2/3)|n - m| > 0` and
`1/|t n - t m| ≤ (3/2)/|n - m|`. Split `A.erase n` into `m < n` and `¬ m < n` (that is `m > n`). On each side
`m ↦ (n - m).natAbs` is injective with values in `[1, K]`, `K = ⌊2R + 1⌋₊` (since `|n - m| ≤ |n| + |m| ≤ 2R`),
so each side is at most `(3/2) H_K`. Finally `H_K ≤ 1 + log(2R + 1)` (Mathlib `harmonic_floor_le_one_add_log`;
`2R + 1 ≥ 1` because `R ≥ |n| ≥ 0`).
-/

namespace SepGateF692

open Finset

/-- One side: if `g` is injective on `S` with values in `[1, K]` and `f ≤ c / g` on `S` (`c ≥ 0`),
then `∑_{m ∈ S} f m ≤ c · H_K`. -/
theorem side_le (S : Finset ℤ) (f : ℤ → ℝ) (g : ℤ → ℕ) (K : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hinj : Set.InjOn g (S : Set ℤ))
    (hpos : ∀ m ∈ S, 1 ≤ g m) (hle : ∀ m ∈ S, g m ≤ K)
    (hf : ∀ m ∈ S, f m ≤ c / (g m : ℝ)) :
    ∑ m ∈ S, f m ≤ c * (harmonic K : ℝ) := by
  calc ∑ m ∈ S, f m ≤ ∑ m ∈ S, c / (g m : ℝ) := sum_le_sum hf
    _ = ∑ j ∈ S.image g, c / (j : ℝ) := (sum_image (f := fun j : ℕ => c / (j : ℝ)) hinj).symm
    _ ≤ ∑ j ∈ Icc 1 K, c / (j : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
          exact mem_Icc.mpr ⟨hpos m hm, hle m hm⟩
        · intro j _ _
          positivity
    _ = c * (harmonic K : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
        refine sum_congr rfl (fun j _ => ?_)
        push_cast
        rw [div_eq_mul_inv]

/-- `ArcsZSPlan.Sep`, exactly as frozen. -/
theorem sep : ArcsZSPlan.Sep := by
  intro A t R n hn ht hsep hR
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR n hn)
  -- the cast of `(n - m).natAbs` is `|n - m|` in `ℝ`
  have hcast : ∀ m : ℤ, (((n - m).natAbs : ℕ) : ℝ) = |(n : ℝ) - (m : ℝ)| := by
    intro m
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  -- pointwise bound
  have key : ∀ m ∈ A.erase n, 1 / |t n - t m| ≤ (3 / 2 : ℝ) / (((n - m).natAbs : ℕ) : ℝ) := by
    intro m hm
    obtain ⟨hmn, hmA⟩ := mem_erase.mp hm
    have h3 : 3 ≤ |n - m| := hsep n hn m hmA (Ne.symm hmn)
    obtain ⟨htn1, htn2⟩ := ht n hn
    obtain ⟨htm1, htm2⟩ := ht m hmA
    have hlow : (2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)| ≤ |t n - t m| := by
      rcases le_abs.mp h3 with h | h
      · have hr : (3 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h
          push_cast at this
          linarith
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have hr : (3 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h
          push_cast at this
          linarith
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have h3r : (3 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
      have := (Int.cast_le (R := ℝ)).mpr h3
      rw [Int.cast_abs, Int.cast_sub] at this
      push_cast at this
      linarith
    have hpos : (0 : ℝ) < (2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)| := by linarith
    have hne : |(n : ℝ) - (m : ℝ)| ≠ 0 := (by linarith : (0 : ℝ) < |(n : ℝ) - (m : ℝ)|).ne'
    calc 1 / |t n - t m| ≤ 1 / ((2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)|) :=
          one_div_le_one_div_of_le hpos hlow
      _ = (3 / 2 : ℝ) / (((n - m).natAbs : ℕ) : ℝ) := by
          rw [hcast m]
          field_simp
  -- the bound `(n - m).natAbs ≤ ⌊2R + 1⌋₊` on `A`
  have hbound : ∀ m ∈ A, (n - m).natAbs ≤ ⌊2 * R + 1⌋₊ := by
    intro m hm
    apply Nat.le_floor
    rw [hcast m]
    have h1 := abs_le.mp (hR n hn)
    have h2 := abs_le.mp (hR m hm)
    rw [abs_le]
    constructor <;> linarith
  -- split by side
  rw [← sum_filter_add_sum_filter_not (A.erase n) (fun m => m < n) (fun m => 1 / |t n - t m|)]
  have hL : ∑ m ∈ (A.erase n).filter (fun m => m < n), 1 / |t n - t m| ≤
      (3 / 2 : ℝ) * (harmonic ⌊2 * R + 1⌋₊ : ℝ) := by
    apply side_le _ _ (fun m => (n - m).natAbs) _ (3 / 2) (by norm_num)
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter, mem_erase] at hx hy
      obtain ⟨⟨_, _⟩, hx2⟩ := hx
      obtain ⟨⟨_, _⟩, hy2⟩ := hy
      simp only at hxy
      omega
    · intro m hm
      obtain ⟨⟨hmn, _⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      show 1 ≤ (n - m).natAbs
      omega
    · intro m hm
      obtain ⟨⟨_, hmA⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      exact hbound m hmA
    · intro m hm
      exact key m (mem_filter.mp hm).1
  have hU : ∑ m ∈ (A.erase n).filter (fun m => ¬ m < n), 1 / |t n - t m| ≤
      (3 / 2 : ℝ) * (harmonic ⌊2 * R + 1⌋₊ : ℝ) := by
    apply side_le _ _ (fun m => (n - m).natAbs) _ (3 / 2) (by norm_num)
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter, mem_erase] at hx hy
      obtain ⟨⟨hx1, _⟩, hx2⟩ := hx
      obtain ⟨⟨hy1, _⟩, hy2⟩ := hy
      simp only at hxy
      omega
    · intro m hm
      obtain ⟨⟨hmn, _⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      show 1 ≤ (n - m).natAbs
      omega
    · intro m hm
      obtain ⟨⟨_, hmA⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      exact hbound m hmA
    · intro m hm
      exact key m (mem_filter.mp hm).1
  have hH : (harmonic ⌊2 * R + 1⌋₊ : ℝ) ≤ 1 + Real.log (2 * R + 1) :=
    harmonic_floor_le_one_add_log _ (by linarith)
  linarith

end SepGateF692
