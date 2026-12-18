import Ls905Reindex

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1000000

abbrev Tuple (X : Data) := (i : Fin X.K) → {p : ℕ // p ∈ P X i}
def products (X : Data) : Finset ℕ := (univ : Finset (Tuple X)).image (fun a => av a)
def blk (A : Finset ℕ) (Y : ℕ) : Finset ℕ := A.filter (fun a => Y < a ∧ a ≤ 2 * Y)

lemma av_pos {X : Data} (a : Tuple X) : 0 < av a := by
  apply prod_pos
  intro i hi
  exact (mem_filter.mp (a i).property).2.pos

lemma product_bounds (K0 : ℕ) (X : Data) (hK : X.K = K0) (hK0 : 1 ≤ K0)
    (x θ f : ℝ) (hB : Bands X x θ f) :
    ∀ a ∈ products X, 2 ≤ a ∧ f < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp ((K0 : ℝ) * Real.log x ^ θ) := by
  intro a ha
  obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
  have hpos := av_pos t
  let i : Fin X.K := ⟨0, by omega⟩
  have hi : (t i).val ≤ av t := Nat.le_of_dvd hpos (dvd_prod_of_mem (fun j => (t j).val) (mem_univ i))
  have hprime := (mem_filter.mp (t i).property).2
  refine ⟨hprime.two_le.trans hi, (hB.2.2 i _ (t i).property).1.trans_le (by exact_mod_cast hi), ?_⟩
  calc (av t : ℝ) = ∏ j : Fin X.K, ((t j).val : ℝ) := by simp [av, Nat.cast_prod]
    _ ≤ ∏ _j : Fin X.K, Real.exp (Real.log x ^ θ) := by
      apply prod_le_prod₀
      · intro j hj
        positivity
      · intro j hj
        exact (hB.2.2 j _ (t j).property).2
    _ = Real.exp ((K0 : ℝ) * Real.log x ^ θ) := by simp [hK, Real.exp_nat_mul]

lemma fb_products (X : Data) (hinj : Function.Injective (av (X := X)))
    (ξ γ : ℕ → ℂ) (N : ℕ) :
    Fb X ξ γ N = ∑ a ∈ products X, if a ∣ N then ξ a * γ (N / a) else 0 := by
  unfold Fb products
  rw [sum_image]
  intro a ha b hb he
  exact hinj he

lemma dyadic_sum (A : Finset ℕ) (m : ℕ) (g : ℕ → ℂ) :
    (∑ k ∈ range m, ∑ a ∈ blk A (2 ^ k), g a) =
    ∑ a ∈ A.filter (fun a => 1 < a ∧ a ≤ 2 ^ m), g a := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero]
    symm
    apply sum_eq_zero
    intro a ha
    have := (mem_filter.mp ha).2
    omega
  | succ m ih =>
    rw [sum_range_succ, ih]
    simp only [blk, sum_filter, ← sum_add_distrib, pow_succ]
    apply sum_congr rfl
    intro a ha
    have hp : 1 ≤ 2 ^ m := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))
    split_ifs <;> (first | omega | ring)

lemma dyadic_partition (A : Finset ℕ) (m : ℕ) (g : ℕ → ℂ)
    (hA : ∀ a ∈ A, 1 < a ∧ a ≤ 2 ^ m) :
    (∑ a ∈ A, g a) = ∑ k ∈ range m, ∑ a ∈ blk A (2 ^ k), g a := by
  rw [dyadic_sum, filter_true_of_mem hA]

lemma multiples (a Y lo hi : ℕ) (hY : 1 ≤ Y) (ha : Y < a) (hlo : 1 ≤ lo)
    (g : ℕ → ℂ) :
    (∑ N ∈ Icc lo hi, if a ∣ N then g (N / a) else 0) =
    ∑ h ∈ Icc 1 (hi / Y), if lo ≤ a * h ∧ a * h ≤ hi then g h else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun N hN => N / a)
  · intro N hN
    obtain ⟨hN, haN⟩ := mem_filter.mp hN
    obtain ⟨hl, hh⟩ := mem_Icc.mp hN
    have he : a * (N / a) = N := Nat.mul_div_cancel' haN
    have hp : 1 ≤ N / a := by nlinarith
    have hcut : N / a ≤ hi / Y := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hcut⟩, by rw [he]; exact ⟨hl, hh⟩⟩
  · intro N hN M hM he
    have haN := (mem_filter.mp hN).2
    have haM := (mem_filter.mp hM).2
    rw [← Nat.mul_div_cancel' haN, ← Nat.mul_div_cancel' haM, he]
  · intro h hh
    obtain ⟨hh, hl, hu⟩ := mem_filter.mp hh
    refine ⟨a * h, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu⟩, dvd_mul_right _ _⟩, ?_⟩
    exact Nat.mul_div_cancel_left h (by omega)
  · intro N hN
    rfl

lemma induced_blocks (X : Data) (hinj : Function.Injective (av (X := X)))
    (m r d lo hi : ℕ) (ψ : DirichletCharacter ℂ r) (ξ γ : ℕ → ℂ)
    (hlo : 1 ≤ lo) (hA : ∀ a ∈ products X, 1 < a ∧ a ≤ 2 ^ m) :
    indSum (Fb X ξ γ) lo hi d r ψ =
      ∑ k ∈ range m, rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi := by
  unfold indSum
  simp_rw [fb_products X hinj, sum_mul]
  rw [sum_comm]
  rw [dyadic_partition (products X) m _ hA]
  apply sum_congr rfl
  intro k hk
  unfold rect
  apply sum_congr rfl
  intro a ha
  have hak := (mem_filter.mp ha).2
  have hY : 1 ≤ 2 ^ k := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))
  calc
    _ = ∑ N ∈ Icc lo hi, if a ∣ N then
        ξ a * γ (N / a) * ψ ((a * (N / a) : ℕ) : ZMod r) *
          (if Nat.Coprime (a * (N / a)) d then (1 : ℂ) else 0) else 0 := by
      apply sum_congr rfl
      intro N hN
      by_cases haN : a ∣ N
      · simp only [if_pos haN]
        rw [Nat.mul_div_cancel' haN]
      · simp [haN]
    _ = ∑ h ∈ Icc 1 (hi / (2 ^ k)), if lo ≤ a * h ∧ a * h ≤ hi then
        ξ a * γ h * ψ ((a * h : ℕ) : ZMod r) *
          (if Nat.Coprime (a * h) d then (1 : ℂ) else 0) else 0 :=
      multiples a (2 ^ k) lo hi hY hak.1 hlo
        (fun h => ξ a * γ h * ψ ((a * h : ℕ) : ZMod r) *
          (if Nat.Coprime (a * h) d then (1 : ℂ) else 0))
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      rw [Nat.cast_mul, map_mul]
      simp only [Nat.coprime_mul_iff_left]
      split_ifs <;> (first | tauto | ring)

end
end Ls905
