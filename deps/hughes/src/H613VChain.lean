import H613VInterval

/-!
unit prototype, module 3: chaining the intervals `(A 4^j, A 4^(j+1)]`, `j < K`.

`S a b` is the sum of `1/p` over the primes `p` with `a < p ≤ b` (local abbreviation for the
proof only; it never appears in a statement that will be frozen).
-/

namespace HeadBand613

open Real

/-- Sum of `1/p` over the primes in `(a, b]`. Proof-local. -/
noncomputable def S (a b : ℕ) : ℝ := ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p

lemma S_nonneg (a b : ℕ) : 0 ≤ S a b :=
  Finset.sum_nonneg (fun p _ => by positivity)

lemma S_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : S a b + S b c = S a c := by
  unfold S
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ hab hbc

lemma S_mono_right {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : S a b ≤ S a c := by
  rw [← S_add hab hbc]
  linarith [S_nonneg b c]

lemma S_self (a : ℕ) : S a a = 0 := by
  simp [S]

/-- Chaining: if `A ≥ 3794948` and `log (A 4^K) ≤ L`, then the primes in `(A, A 4^K]`
contribute at least `K (log 2 / 4) / L`. -/
theorem chain (A K : ℕ) (hA : 3794948 ≤ A) (L : ℝ) (hL : Real.log ((A : ℝ) * 4 ^ K) ≤ L) :
    (K : ℝ) * (Real.log 2 / 4 / L) ≤ S A (A * 4 ^ K) := by
  have hA1 : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
  have key : ∀ j : ℕ, j ≤ K → (j : ℝ) * (Real.log 2 / 4 / L) ≤ S A (A * 4 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [S_self]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hAj : A ≤ A * 4 ^ j := Nat.le_mul_of_pos_right A (by positivity)
      have hstep := interval_recip (A * 4 ^ j) (le_trans hA hAj)
      have heq : A * 4 ^ (j + 1) = 4 * (A * 4 ^ j) := by ring
      rw [heq, ← S_add hAj (by omega : A * 4 ^ j ≤ 4 * (A * 4 ^ j))]
      -- the new interval's log is at most L
      have hcast : ((A * 4 ^ j : ℕ) : ℝ) = (A : ℝ) * 4 ^ j := by push_cast; ring
      have hpos : (1 : ℝ) < 4 * ((A * 4 ^ j : ℕ) : ℝ) := by
        rw [hcast]
        have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hle : 4 * ((A * 4 ^ j : ℕ) : ℝ) ≤ (A : ℝ) * 4 ^ K := by
        rw [hcast]
        have : (4 : ℝ) ^ (j + 1) ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) hj
        rw [pow_succ] at this
        nlinarith
      have hlog : Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) ≤ L :=
        (Real.log_le_log (by linarith) hle).trans hL
      have hlogpos : 0 < Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) := Real.log_pos hpos
      have hdiv : Real.log 2 / 4 / L ≤ Real.log 2 / 4 / Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hlogpos hlog
      have hS : Real.log 2 / 4 / Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) ≤
          S (A * 4 ^ j) (4 * (A * 4 ^ j)) := hstep
      push_cast
      linarith
  exact key K le_rfl

end HeadBand613
