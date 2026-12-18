import TypeIPieces972

open Classical Finset Dirty EngineEnd ArcsAL

namespace Audit983FE

theorem sig_norm_le (ξ : ℕ → ℂ) (hξ : ∀ n, ‖ξ n‖ ≤ 1) (n : ℕ) : ‖EngineEnd.sig ξ n‖ ≤ 1 := by
  unfold EngineEnd.sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hξ p)

theorem finiteError : CofTypeITrunc959.FiniteError := by
  intro hCo hFb hH X ξ γ g fa ν x κ hx hdisj hξ hγ hg hN
  obtain ⟨-, -, h3, h4⟩ := hCo x κ g hx hg
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hpos : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 1 ≤ n := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    omega
  have hdiff : CofPlan.Sfa X ξ γ fa ν x (CofPlan.c2 x κ g) -
      CofPlan.Sfa X ξ γ fa ν x (CofTypeI959.truncated x κ g) =
      ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n => x ^ (1 / 100 : ℝ) < (ArcsAL.sPart (Rough.Zc x κ) n : ℝ)),
        (-(CofTypeI959.truncated x κ g n)) *
          TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
    unfold CofPlan.Sfa
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not (Ioc ⌊x⌋₊ ⌊2 * x⌋₊)
      (fun n => x ^ (1 / 100 : ℝ) < (ArcsAL.sPart (Rough.Zc x κ) n : ℝ))]
    have hzero : ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n => ¬ (x ^ (1 / 100 : ℝ) < (ArcsAL.sPart (Rough.Zc x κ) n : ℝ))),
        (CofPlan.c2 x κ g n * TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) -
          CofTypeI959.truncated x κ g n *
            TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [Finset.mem_filter] at hn
      have hle : (ArcsAL.sPart (Rough.Zc x κ) n : ℝ) ≤ x ^ (1 / 100 : ℝ) := not_lt.mp hn.2
      rw [h3 n (hpos n hn.1) hle, sub_self]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_filter] at hn
    have hc2 : CofPlan.c2 x κ g n = 0 := by
      unfold CofPlan.c2
      rw [if_neg (not_le.mpr hn.2)]
    rw [hc2, zero_mul, zero_sub, neg_mul]
  have hbound : ‖∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n => x ^ (1 / 100 : ℝ) < (ArcsAL.sPart (Rough.Zc x κ) n : ℝ)),
        (-(CofTypeI959.truncated x κ g n)) *
          TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
      ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n => x ^ (1 / 100 : ℝ) < (ArcsAL.sPart (Rough.Zc x κ) n : ℝ)),
        (TypeI.tau 3 n : ℝ) * ((((fa : ℤ) * n + ν).toNat.divisors.card : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [norm_mul, norm_neg]
    exact mul_le_mul (h4 n (hpos n hn.1))
      (hFb X (EngineEnd.sig ξ) γ hdisj (sig_norm_le ξ hξ) hγ _ (hN n hn.1))
      (norm_nonneg _) (Nat.cast_nonneg _)
  have hH' := hH (Ioc ⌊x⌋₊ ⌊2 * x⌋₊)
    ((Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun n => x ^ (1 / 100 : ℝ) < (ArcsAL.sPart (Rough.Zc x κ) n : ℝ)))
    (fun n => (TypeI.tau 3 n : ℝ)) (fun n => ((((fa : ℤ) * n + ν).toNat.divisors.card : ℕ) : ℝ))
    (Finset.filter_subset _ _)
  rw [hdiff]
  calc _ ≤ (∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n => x ^ (1 / 100 : ℝ) < (ArcsAL.sPart (Rough.Zc x κ) n : ℝ)),
        (TypeI.tau 3 n : ℝ) * ((((fa : ℤ) * n + ν).toNat.divisors.card : ℕ) : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 4
    _ ≤ _ := hH'

end Audit983FE

