import FundLemmaPlan

namespace FundLemmaWeightAssembly

open Finset FundLemma FundLemmaPlan
open Classical

def ScalarTail : Prop :=
  ∀ (S : Finset ℕ) (b : ℕ) (t : ℝ), b ≤ 1 → 0 ≤ t →
    (∀ n ∈ S, 2 ≤ n ∧ n % 2 = b ∧ t < (n : ℝ)) →
    (∑ n ∈ S, (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ))) ≤
      Real.exp (-1 - t)

theorem v_nonneg (g : ℕ → ℝ) (z : ℝ) (hg : admissibleDensity g z) :
    0 ≤ V g z := by
  apply Finset.prod_nonneg
  intro p hp
  exact sub_nonneg.mpr (le_of_lt (hg p hp).2)

theorem depth_sum_le
    (hL : Localisation) (hB : OneDepthBound) (hT : ScalarTail)
    (kappa K z D : ℝ) (g : ℕ → ℝ) (b : ℕ)
    (hk : 0 < kappa) (hK : 1 ≤ K) (hz : 2 ≤ z) (hD : 0 < D)
    (hg : admissibleDensity g z) (hdim : Dim g kappa K z)
    (hb : b ≤ 1) (ht : 0 ≤ sifting D z - (9 * kappa + 1))
    (hpar : ∀ n : ℕ, n % 2 = b → parityRange (9 * kappa + 1) D z n)
    (hmin : ∀ n : ℕ, n % 2 = b → sifting D z - (9 * kappa + 1) < (n : ℝ) →
      2 ≤ n) :
    (∑ n ∈ (range ((primesLT z).card + 1)).filter (fun n => n % 2 = b),
      Vn (9 * kappa + 1) g D z n) ≤
        V g z * K ^ 10 * Real.exp (9 * kappa - sifting D z) := by
  let t := sifting D z - (9 * kappa + 1)
  let S : Finset ℕ := (range ((primesLT z).card + 1)).filter (fun n => n % 2 = b)
  let T : Finset ℕ := S.filter (fun (n : ℕ) => t < (n : ℝ))
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hvanish : ∀ (n : ℕ), n ∈ S → n ∉ T → Vn (9 * kappa + 1) g D z n = 0 := by
    intro n hn hnt
    have hnle : (n : ℝ) ≤ t := by
      by_contra hnle
      exact hnt (Finset.mem_filter.mpr ⟨hn, lt_of_not_ge hnle⟩)
    exact (hL.2 (9 * kappa + 1) D z n (by linarith) hD hz hnle).2 g
  have heq : (∑ n ∈ T, Vn (9 * kappa + 1) g D z n) =
      ∑ n ∈ S, Vn (9 * kappa + 1) g D z n :=
    Finset.sum_subset hsub hvanish
  have hTmem : ∀ (n : ℕ), n ∈ T → 2 ≤ n ∧ n % 2 = b ∧ t < (n : ℝ) := by
    intro n hn
    obtain ⟨hnS, hnt⟩ := Finset.mem_filter.mp hn
    have hnb : n % 2 = b := (Finset.mem_filter.mp hnS).2
    exact ⟨hmin n hnb hnt, hnb, hnt⟩
  have hC : 0 ≤ V g z * K ^ 10 := mul_nonneg (v_nonneg g z hg) (pow_nonneg (by linarith) _)
  calc
    (∑ n ∈ S, Vn (9 * kappa + 1) g D z n) =
        ∑ n ∈ T, Vn (9 * kappa + 1) g D z n := heq.symm
    _ ≤ ∑ n ∈ T, V g z * K ^ 10 *
        (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact hB.2.2.2 kappa K D z g n hk hK hD hz
        (by have := (hTmem n hn).1; omega) hg hdim (hpar n (hTmem n hn).2.1)
    _ = V g z * K ^ 10 *
        (∑ n ∈ T, (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ))) := by
      rw [Finset.mul_sum]
    _ ≤ V g z * K ^ 10 * Real.exp (-1 - t) :=
      mul_le_mul_of_nonneg_left (hT T b t hb ht hTmem) hC
    _ = V g z * K ^ 10 * Real.exp (9 * kappa - sifting D z) := by
      congr 2
      dsimp [t]
      ring

theorem lower_from_tail
    (hM : MainTermIdentity) (hL : Localisation) (hB : OneDepthBound)
    (hT : ScalarTail) : LowerWeight := by
  intro kappa K z D hk hK hz hD hs g hg hdim
  have ht : 0 ≤ sifting D z - (9 * kappa + 1) := by linarith
  have hpar : ∀ n : ℕ, n % 2 = 0 → parityRange (9 * kappa + 1) D z n := by
    intro n hn
    simpa [parityRange, hn] using hs
  have hmin : ∀ n : ℕ, n % 2 = 0 →
      sifting D z - (9 * kappa + 1) < (n : ℝ) → 2 ≤ n := by
    intro n hn hnt
    have hnpos : 0 < n := by exact_mod_cast (lt_of_le_of_lt ht hnt)
    omega
  have hsum := depth_sum_le hL hB hT kappa K z D g 0 hk hK hz hD hg hdim
    (by norm_num) ht hpar hmin
  have hid := hM.1 (9 * kappa + 1) D z g
  nlinarith

theorem upper_from_tail
    (hM : MainTermIdentity) (hL : Localisation) (hB : OneDepthBound)
    (hT : ScalarTail) : UpperWeight := by
  intro kappa K z D hk hK hz hD hs g hg hdim
  have ht1 : 1 ≤ sifting D z - (9 * kappa + 1) := by linarith
  have ht : 0 ≤ sifting D z - (9 * kappa + 1) := by linarith
  have hpar : ∀ n : ℕ, n % 2 = 1 → parityRange (9 * kappa + 1) D z n := by
    intro n hn
    simp only [parityRange, hn, Nat.one_ne_zero, ↓reduceIte]
    linarith
  have hmin : ∀ n : ℕ, n % 2 = 1 →
      sifting D z - (9 * kappa + 1) < (n : ℝ) → 2 ≤ n := by
    intro n _ hnt
    have hn1 : 1 < n := by exact_mod_cast (lt_of_le_of_lt ht1 hnt)
    omega
  have hsum := depth_sum_le hL hB hT kappa K z D g 1 hk hK hz hD hg hdim
    (by norm_num) ht hpar hmin
  have hid := hM.2.1 (9 * kappa + 1) D z g
  nlinarith

end FundLemmaWeightAssembly
