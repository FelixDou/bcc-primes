import Mathlib
namespace HeadV613
noncomputable def nextPrime (N : ℕ) : ℕ :=
  if h : N = 0 then 2 else Classical.choose (Nat.exists_prime_lt_and_le_two_mul N h)
lemma next_spec (N : ℕ) (hN : 0 < N) :
    (nextPrime N).Prime ∧ N < nextPrime N ∧ nextPrime N ≤ 2*N := by
  simpa only [nextPrime, dif_neg (Nat.ne_of_gt hN)] using
    Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul N (Nat.ne_of_gt hN))
noncomputable def chain (N : ℕ) : ℕ → ℕ
  | 0 => N
  | n+1 => nextPrime (chain N n)
lemma chain_pos (N : ℕ) (hN : 0 < N) (j : ℕ) : 0 < chain N j := by
  induction j with
  | zero => exact hN
  | succ j ih => exact (next_spec _ ih).1.pos
lemma chain_step (N : ℕ) (hN : 0 < N) (j : ℕ) :
    (chain N (j+1)).Prime ∧ chain N j < chain N (j+1) ∧
      chain N (j+1) ≤ 2*chain N j := next_spec _ (chain_pos N hN j)
lemma chain_strict (N : ℕ) (hN : 0 < N) : StrictMono (chain N) :=
  strictMono_nat_of_lt_succ fun j => (chain_step N hN j).2.1
lemma chain_bound (N : ℕ) (hN : 0 < N) (j : ℕ) : chain N j ≤ 2^j*N := by
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    calc
      chain N (j+1) ≤ 2*chain N j := (chain_step N hN j).2.2
      _ ≤ 2*(2^j*N) := Nat.mul_le_mul_left _ ih
      _ = 2^(j+1)*N := by ring
lemma chain_base_lt (N : ℕ) (hN : 0 < N) (j : ℕ) (hj : 0 < j) : N < chain N j :=
  chain_strict N hN hj
lemma chain_prime (N : ℕ) (hN : 0 < N) (j : ℕ) (hj : 0 < j) : (chain N j).Prime := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  exact (chain_step N hN j).1
lemma balancing (B A : ℕ) (hA : 0 < A) (hBA : A ≤ B) :
    ∃ q : ℕ, q.Prime ∧ B < q*A ∧ q*A ≤ 2*B ∧ B/A < q ∧ q ≤ 2*(B/A) := by
  have hy : 0 < B/A := Nat.div_pos hBA hA
  obtain ⟨hq,hlo,hhi⟩ := next_spec (B/A) hy
  refine ⟨nextPrime (B/A), hq, ?_, ?_, hlo, hhi⟩
  · exact (Nat.div_lt_iff_lt_mul hA).mp hlo
  · calc
      nextPrime (B/A)*A ≤ (2*(B/A))*A := Nat.mul_le_mul_right _ hhi
      _ = 2*((B/A)*A) := by ring
      _ ≤ 2*B := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
lemma dyadic_window (D : ℕ) (hD : 0 < D) :
    2^(Nat.log 2 D) ≤ D ∧ D < 2*2^(Nat.log 2 D) := by
  constructor
  · exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hD)
  · simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
end HeadV613
