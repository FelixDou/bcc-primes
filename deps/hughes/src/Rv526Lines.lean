import RootEdgeRegionCount487
import RootClassEstimate479

/-! Reviewer check, steps R2-R3 of the n113 proof:
BandHyp gives injective site values; the line merge (L); the density and the
ClassEstimate main term in the RegionCount normalization. -/

namespace Rv526
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

theorem val_inj (X : Data) (hB : BandHyp X) : Function.Injective (val (X := X)) := by
  rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ h
  simp only [val] at h
  subst h
  have hai : a ∈ X.band i := (Finset.mem_filter.1 ha).1
  have haj : a ∈ X.band j := (Finset.mem_filter.1 hb).1
  by_cases hij : i = j
  · subst hij; rfl
  · exact ((Finset.disjoint_left.1 (hB.2 i j hij)) hai haj).elim

open Classical in
noncomputable def lamOf (X : Data) (p : Key X) : (n : ℕ) → Option (ZMod n) :=
  fun n => if n ∈ p.2.1.image val then lineP n e1 else lineP n p.1

open Classical in
theorem linesAt_iff (X : Data) (hB : BandHyp X) (ν : ℤ) (T : ℝ) (p : Key X)
    (hp : p ∈ keys X ν T) (Q : Vec) :
    linesAt X ν p Q ↔ ∀ n ∈ primes X p, ellP n ν Q.1 (cOf Q) = lamOf X p n := by
  have hp' := hp
  simp only [keys, Finset.mem_filter] at hp'
  have hcoh : ∀ q ∈ p.2.1 ∩ p.2.2, lineP (val q) e1 = lineP (val q) p.1 := hp'.2.2
  constructor
  · rintro ⟨hG, hH⟩ n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
    by_cases hqG : val q ∈ p.2.1.image val
    · obtain ⟨q', hq', hqq'⟩ := Finset.mem_image.1 hqG
      have hqq : q' = q := val_inj X hB hqq'
      subst hqq
      simp only [lamOf, if_pos hqG]
      exact hG q' hq'
    · simp only [lamOf, if_neg hqG]
      rcases Finset.mem_union.1 hq with h | h
      · exact absurd (Finset.mem_image_of_mem val h) hqG
      · exact hH q h
  · intro h
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have hn : val q ∈ primes X p :=
        Finset.mem_image_of_mem val (Finset.mem_union_left _ hq)
      have := h (val q) hn
      simp only [lamOf, if_pos (Finset.mem_image_of_mem val hq)] at this
      exact this
    · have hn : val q ∈ primes X p :=
        Finset.mem_image_of_mem val (Finset.mem_union_right _ hq)
      have := h (val q) hn
      by_cases hqG : val q ∈ p.2.1.image val
      · obtain ⟨q', hq', hqq'⟩ := Finset.mem_image.1 hqG
        have hqq : q' = q := val_inj X hB hqq'
        subst hqq
        simp only [lamOf, if_pos hqG] at this
        rw [this]
        exact hcoh q' (Finset.mem_inter.2 ⟨hq', hq⟩)
      · simp only [lamOf, if_neg hqG] at this
        exact this

open Classical in
theorem density_eq (X : Data) (hB : BandHyp X) (p : Key X) :
    density X p = ∏ n ∈ primes X p, ((n : ℝ) + 1)⁻¹ := by
  unfold density densG primes
  rw [Finset.prod_image (by intro a _ b _ h; exact val_inj X hB h)]

/-- The n66 main term at a cell equals the RegionCount main term times the cell volume. -/
theorem mainterm_eq (X : Data) (hB : BandHyp X) (p : Key X) (A B a1 b1 a2 b2 a3 b3 : ℝ) :
    A * B * (b1 - a1) * (b2 - a2) * (b3 - a3) / (Real.pi ^ 2 / 6) *
        ∏ n ∈ primes X p, ((n : ℝ) + 1)⁻¹ =
      A * B / (Real.pi ^ 2 / 6) * density X p * ((b1 - a1) * (b2 - a2) * (b3 - a3)) := by
  rw [density_eq X hB p]; ring

/-- The n66 modulus is the RegionCount modulus. -/
theorem modulus_eq (X : Data) (p : Key X) :
    (RootEdge487.modulus X p : ℕ) = RootDecomp479.modulus (primes X p) := rfl

/-- 0 ≤ κ ≤ A B for κ = A B / ζ · density. -/
theorem kappa_bounds (X : Data) (hB : BandHyp X) (p : Key X) (A B : ℝ) (hA : 0 ≤ A)
    (hB' : 0 ≤ B) :
    0 ≤ A * B / (Real.pi ^ 2 / 6) * density X p ∧
      A * B / (Real.pi ^ 2 / 6) * density X p ≤ A * B := by
  have hd0 : 0 ≤ density X p := by
    rw [density_eq X hB p]
    exact Finset.prod_nonneg (fun n _ => by positivity)
  have hd1 : density X p ≤ 1 := by
    rw [density_eq X hB p]
    exact Finset.prod_le_one₀ (fun n _ => by positivity)
      (fun n _ => inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hz : 1 ≤ Real.pi ^ 2 / 6 := by nlinarith
  have hAB : 0 ≤ A * B := mul_nonneg hA hB'
  have hq : A * B / (Real.pi ^ 2 / 6) ≤ A * B := div_le_self hAB hz
  have hq0 : 0 ≤ A * B / (Real.pi ^ 2 / 6) := div_nonneg hAB (by positivity)
  refine ⟨mul_nonneg hq0 hd0, ?_⟩
  calc A * B / (Real.pi ^ 2 / 6) * density X p ≤ A * B / (Real.pi ^ 2 / 6) * 1 :=
        mul_le_mul_of_nonneg_left hd1 hq0
    _ ≤ A * B := by rw [mul_one]; exact hq

end Rv526
