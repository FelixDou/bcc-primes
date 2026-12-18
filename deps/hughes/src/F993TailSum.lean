import F993BadPart
import F993ClassErrorTools
noncomputable section
open Classical Finset CofTypeI959
namespace F993TailSum

theorem rectangle (B Q : ℕ) (Y : ℝ) (hB : B ≠ 0) :
    (∑ y ∈ (Icc 1 Q).filter (fun y => Y < (badPart B y : ℝ)), (y.divisors.card : ℝ)/y) ≤
      (∑ u ∈ (Icc 1 Q).filter (fun u => supportedOn B u ∧ Y < (u : ℝ)), (TypeI.tau 4 u : ℝ)/u)*
        (∑ z ∈ Icc 1 Q, (z.divisors.card : ℝ)/z) := by
  let S := (Icc 1 Q).filter (fun y => Y < (badPart B y : ℝ))
  let U := (Icc 1 Q).filter (fun u => supportedOn B u ∧ Y < (u : ℝ))
  let V := Icc 1 Q
  let i : ℕ → ℕ × ℕ := fun y => (badPart B y,y / badPart B y)
  let g : ℕ × ℕ → ℝ := fun p => ((TypeI.tau 4 p.1 : ℝ)/p.1)*((p.2.divisors.card : ℝ)/p.2)
  have hinj : ∀ a ∈ S, ∀ b ∈ S, i a = i b → a = b := by
    intro a ha b hb heq
    have ha1 := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hb1 := (mem_Icc.mp (mem_filter.mp hb).1).1
    have hdA := (F993BadPart.decomposition B a hB (by omega)).2.2.2
    have hdB := (F993BadPart.decomposition B b hB (by omega)).2.2.2
    have hp := congrArg (fun p : ℕ × ℕ => p.1*p.2) heq
    simpa only [i,hdA,hdB] using hp
  have hsub : S.image i ⊆ U ×ˢ V := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨hyI,hyY⟩ := mem_filter.mp hy
    have hy1 := (mem_Icc.mp hyI).1
    have hyQ := (mem_Icc.mp hyI).2
    have hd := F993BadPart.decomposition B y hB (by omega)
    have huQ := (Nat.le_of_dvd (by omega) (F993BadPart.divides B y (by omega))).trans hyQ
    have hzQ := (Nat.div_le_self y (badPart B y)).trans hyQ
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd.1.1,huQ⟩,hd.1,hyY⟩,
      mem_Icc.mpr ⟨hd.2.1,hzQ⟩⟩
  have hpoint : ∀ y ∈ S, (y.divisors.card : ℝ)/y ≤ g (i y) := by
    intro y hy
    have hy1 := (mem_Icc.mp (mem_filter.mp hy).1).1
    have hd := F993BadPart.decomposition B y hB (by omega)
    have hcard : (y.divisors.card : ℝ) ≤ (TypeI.tau 4 (badPart B y) : ℝ)*(y / badPart B y).divisors.card := by
      have h1 := F993ClassError.divisor_submul (badPart B y) (y / badPart B y)
      have h1' : y.divisors.card ≤ (badPart B y).divisors.card*(y / badPart B y).divisors.card := by
        simpa only [hd.2.2.2] using h1
      have h2 := F993ClassError.divisor_le_tau_four (badPart B y)
      exact_mod_cast h1'.trans (Nat.mul_le_mul_right _ h2)
    calc
      _ ≤ ((TypeI.tau 4 (badPart B y) : ℝ)*(y / badPart B y).divisors.card)/y :=
        div_le_div_of_nonneg_right hcard (by positivity)
      _ = g (i y) := by
        dsimp [g,i]
        have hu0 : (badPart B y : ℝ) ≠ 0 := by exact_mod_cast F993BadPart.nonzero B y
        have hz0 : ((y / badPart B y : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : y / badPart B y ≠ 0)
        have heq : (y : ℝ) = (badPart B y : ℝ)*(y / badPart B y : ℕ) := by exact_mod_cast hd.2.2.2.symm
        rw [heq]
        field_simp
  calc
    _ ≤ ∑ y ∈ S, g (i y) := sum_le_sum hpoint
    _ = ∑ p ∈ S.image i, g p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ U ×ˢ V, g p := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by dsimp [g]; positivity)
    _ = _ := by
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro u hu
      rw [mul_sum]

end F993TailSum
