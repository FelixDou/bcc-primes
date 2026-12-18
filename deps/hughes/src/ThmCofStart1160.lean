import ThmCofFixture1160

namespace ThmCofStart1160

private theorem index_le {K : ℕ} (t : Fin K → ℕ) (ht : StrictMono t)
    (n : ℕ) (hn : n < K) : n ≤ t ⟨n, hn⟩ := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      have hn' : n < K := by omega
      have hs := ht (show (⟨n, hn'⟩ : Fin K) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      have hi := ih hn'
      omega

theorem main : ThmCofPins.StartCons := by
  classical
  constructor
  · intro K c θ x w1 hc hw hlast
    let weights : Fin K → ℝ := fun i => w1 * (8 * c) ^ (i : ℕ)
    let bands : Fin K → Finset ℕ := fun i =>
      (Finset.range (⌊Real.exp (c * weights i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (weights i) < (p : ℝ))
    refine ⟨ThmCofFixture1160.makeData K bands weights, rfl, ?_, fun _ => rfl⟩
    refine ⟨fun _ => rfl, ⟨fun i => (i : ℕ), Fin.val_strictMono, fun _ => rfl⟩, ?_⟩
    intro i
    change c * (w1 * (8 * c) ^ (i : ℕ)) ≤ Real.log x ^ θ
    have hc0 : 0 ≤ c := by linarith
    have hib : (i : ℕ) < K := i.isLt
    have hi : (i : ℕ) ≤ K - 1 := by omega
    have hp : (8 * c) ^ (i : ℕ) ≤ (8 * c) ^ (K - 1) :=
      pow_le_pow_right₀ hc hi
    calc
      c * (w1 * (8 * c) ^ (i : ℕ)) ≤ c * (w1 * (8 * c) ^ (K - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hw) hc0
      _ = c * (8 * c) ^ (K - 1) * w1 := by ring
      _ ≤ Real.log x ^ θ := hlast
  · intro K c θ x w1 X hc hw hK hX hbands
    rcases hbands with ⟨_, ⟨t, ht, hweights⟩, hupper⟩
    have hlast : K - 1 < X.K := by omega
    let i : Fin X.K := ⟨K - 1, hlast⟩
    have hi : K - 1 ≤ t i := index_le t ht (K - 1) hlast
    have hp : (8 * c) ^ (K - 1) ≤ (8 * c) ^ (t i) :=
      pow_le_pow_right₀ hc hi
    have hc0 : 0 ≤ c := by linarith
    calc
      c * (8 * c) ^ (K - 1) * w1 = c * (w1 * (8 * c) ^ (K - 1)) := by ring
      _ ≤ c * (w1 * (8 * c) ^ (t i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hw) hc0
      _ = c * X.w i := by rw [hweights i]
      _ ≤ Real.log x ^ θ := hupper i

end ThmCofStart1160
