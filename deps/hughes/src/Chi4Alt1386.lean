import SqTwistPlan

namespace Chi4Alt1386
open Finset Filter
open scoped Topology

noncomputable def c (n : ℕ) : ℝ := ((ZMod.χ₄ n : ℤ) : ℝ)

lemma c_even (k : ℕ) : c (2*k) = 0 := by
  unfold c
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  norm_num

lemma c_odd (k : ℕ) : c (2*k+1) = (-1:ℝ)^k := by
  have h := ZMod.χ₄_eq_neg_one_pow (n := 2*k+1) (by omega)
  have hd : (2*k+1)/2 = k := by omega
  simpa [c, hd] using congrArg (fun x : ℤ => (x : ℝ)) h

lemma sum_even (w : ℕ → ℝ) (k : ℕ) :
    (∑ n ∈ Icc 1 (2*k), c n * w n) =
      ∑ i ∈ range k, (-1:ℝ)^i * w (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega,
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih, sum_range_succ]
    simp only [show 2*k+1+1 = 2*(k+1) by omega, c_even, zero_mul, add_zero, c_odd]

lemma sum_all (w : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, c n * w n) =
      ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i * w (2*i+1) := by
  rcases Nat.even_or_odd N with h | h
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp h
    simpa only [show (2*k+1)/2 = k by omega] using sum_even w k
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp h
    have he := sum_even w (k+1)
    rw [show 2*(k+1) = (2*k+1)+1 by omega, sum_Icc_succ_top (by omega)] at he
    have hz : c (2*k+1+1) = 0 := by convert c_even (k+1) using 1 <;> omega
    simpa [hz, show (2*k+1+1)/2 = k+1 by omega] using he

lemma alt_bounds (f : ℕ → ℝ) (hf : Antitone f) (hp : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, (-1:ℝ)^i * f i ∧
    (∑ i ∈ range n, (-1:ℝ)^i * f i) ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using hp 0
  | succ n ih =>
    have hs : (∑ i ∈ range (n+1), (-1:ℝ)^i * f i) =
        f 0 - ∑ i ∈ range n, (-1:ℝ)^i * f (i+1) := by
      rw [sum_range_succ']
      simp_rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, sum_neg_distrib]
      simp only [pow_zero, one_mul]
      ring
    rw [hs]
    have hb := ih (fun i => f (i+1)) (fun _ _ h => hf (Nat.add_le_add_right h 1))
      (fun i => hp (i+1))
    have hm := hf (show 0 ≤ 1 by omega)
    constructor <;> linarith

lemma alt_error (f : ℕ → ℝ) (hf : Antitone f) (hp : ∀ i, 0 ≤ f i)
    {L : ℝ} (hL : Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * f i) atTop (𝓝 L))
    (n : ℕ) : |(∑ i ∈ range n, (-1:ℝ)^i * f i) - L| ≤ f n := by
  have lo := hf.alternating_series_le_tendsto hL
  have hi := hf.tendsto_le_alternating_series hL
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn
    have h0 := lo k
    have h1 := hi k
    simp only [sum_range_succ, even_two, Even.mul_right, Even.neg_pow, one_pow, one_mul] at h1
    rw [abs_le]
    constructor <;> linarith [hp (2*k)]
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp hn
    have h0 := lo (k+1)
    have h1 := hi k
    rw [show 2*(k+1) = (2*k+1)+1 by omega, sum_range_succ] at h0
    have hs : (-1:ℝ)^(2*k+1) = -1 := by simp [pow_add, pow_mul]
    rw [hs, neg_one_mul] at h0
    rw [abs_le]
    constructor <;> linarith [hp (2*k+1)]

end Chi4Alt1386
