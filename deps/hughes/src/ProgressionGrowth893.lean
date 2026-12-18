import ProgressionCore893

namespace ProgressionProof893
open Dirty TypeI Finset Filter

lemma tupleCardBound893 (X : Data) (B : ℝ) (hB : 0 ≤ B)
    (hpB : ∀ i, ∀ p ∈ P X i, (p : ℝ) ≤ B) :
    (Fintype.card (Tuple893 X) : ℝ) ≤ B ^ X.K := by
  classical
  have hi (i : Fin X.K) : (Fintype.card {p : ℕ // p ∈ P X i} : ℝ) ≤ B := by
    rw [Fintype.card_coe]
    have hs : P X i ⊆ Icc 1 ⌊B⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le, (Nat.le_floor_iff hB).mpr (hpB i p hp)⟩
    have hc : (P X i).card ≤ ⌊B⌋₊ := by simpa using card_le_card hs
    exact le_trans (by exact_mod_cast hc : ((P X i).card : ℝ) ≤ (⌊B⌋₊ : ℝ)) (Nat.floor_le hB)
  calc (Fintype.card (Tuple893 X) : ℝ)
      = ∏ i : Fin X.K, (Fintype.card {p : ℕ // p ∈ P X i} : ℝ) := by
        rw [Fintype.card_pi, Nat.cast_prod]
    _ ≤ ∏ _i : Fin X.K, B := by
        apply prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          exact hi i
    _ = B ^ X.K := by simp

lemma tupleThreshold893 (K : ℕ) (θ : ℝ) (hθ : θ < 1) :
    ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ (X : Data), X.K = K →
      ∀ f : ℝ, Bands X x θ f → ∀ y : ℕ, 1 ≤ y → (y : ℝ) ≤ x ^ (9 / 20 : ℝ) →
        (Fintype.card (Tuple893 X) : ℝ) ≤ x / y := by
  classical
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - θ)).comp Real.tendsto_log_atTop
  obtain ⟨a, ha⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (20 * (K : ℝ) / 11)))
  refine ⟨max 2 a, le_max_left _ _, ?_⟩
  intro x hx X hK f hBands y hy hQ
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlarge : 20 * (K : ℝ) / 11 ≤ Real.log x ^ (1 - θ) := ha x (le_trans (le_max_right _ _) hx)
  have hmul := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hL.le θ)
  rw [← Real.rpow_add hL] at hmul
  have hs : θ + (1 - θ) = 1 := by ring
  rw [hs, Real.rpow_one] at hmul
  have hsmall : (K : ℝ) * Real.log x ^ θ ≤ (11 / 20 : ℝ) * Real.log x := by nlinarith
  have hCard := tupleCardBound893 X (Real.exp (Real.log x ^ θ)) (Real.exp_pos _).le
    (fun i p hp => (hBands.2.2 i p hp).2)
  have hprod : Real.exp ((11 / 20 : ℝ) * Real.log x) * x ^ (9 / 20 : ℝ) = x := by
    rw [Real.rpow_def_of_pos hxpos, ← Real.exp_add]
    convert Real.exp_log hxpos using 1 <;> congr 1 <;> ring
  have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  calc (Fintype.card (Tuple893 X) : ℝ) ≤ Real.exp (Real.log x ^ θ) ^ X.K := hCard
    _ = Real.exp ((K : ℝ) * Real.log x ^ θ) := by rw [hK, Real.exp_nat_mul]
    _ ≤ Real.exp ((11 / 20 : ℝ) * Real.log x) := Real.exp_le_exp.mpr hsmall
    _ ≤ x / y := (le_div_iff₀ hypos).mpr <| by
      calc Real.exp ((11 / 20 : ℝ) * Real.log x) * y
          ≤ Real.exp ((11 / 20 : ℝ) * Real.log x) * x ^ (9 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_left hQ (Real.exp_pos _).le
        _ = x := hprod

end ProgressionProof893
