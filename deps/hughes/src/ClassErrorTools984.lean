import TypeIAssemblyDefs972
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL CofTypeI959 CofTypeICoarse959 CofTypeIAssembly972
namespace CofClassError984

theorem divisor_submul (a b : ℕ) : (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

theorem tau_two (n : ℕ) : TypeI.tau 2 n = n.divisors.card := by
  unfold TypeI.tau
  rw [show (2 : ℕ) = 1+1 from rfl, pow_succ, pow_one, ArithmeticFunction.mul_zeta_apply]
  calc
    _ = ∑ d ∈ n.divisors, (1 : ℕ) := by
      apply sum_congr rfl
      intro d hd
      exact ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'
    _ = _ := by simp

theorem tau_step (k n : ℕ) : TypeI.tau k n ≤ TypeI.tau (k+1) n := by
  by_cases hn : n = 0
  · subst n; simp [TypeI.tau]
  unfold TypeI.tau
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩)

theorem divisor_le_tau_four (n : ℕ) : n.divisors.card ≤ TypeI.tau 4 n := by
  rw [← tau_two]
  exact (tau_step 2 n).trans (tau_step 3 n)

theorem tau_four_pos (n : ℕ) (hn : 1 ≤ n) : 0 < TypeI.tau 4 n := by
  have hd : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  exact hd.trans_le (divisor_le_tau_four n)

theorem normalized_bound (hCoeff : Coefficients) {x κ : ℝ} {g : ℕ → ℂ}
    (hx : 1 ≤ x) (hg : ∀ n, ‖g n‖ ≤ 1) (B u : ℕ) (hu : 1 ≤ u) (z : ℕ) :
    ‖normW x κ g B u z‖ ≤ (TypeI.tau 4 z : ℝ) := by
  unfold normW
  split_ifs with hz
  · rw [norm_div, Complex.norm_natCast]
    have ht : (0 : ℝ) < TypeI.tau 4 u := by exact_mod_cast tau_four_pos u hu
    apply (div_le_iff₀ ht).mpr
    have hw := (hCoeff x κ g hx hg).1 (u*z)
    have hd : ((u*z).divisors.card : ℝ) ≤ (u.divisors.card : ℝ)*z.divisors.card := by
      exact_mod_cast divisor_submul u z
    have hu4 : (u.divisors.card : ℝ) ≤ TypeI.tau 4 u := by exact_mod_cast divisor_le_tau_four u
    have hz4 : (z.divisors.card : ℝ) ≤ TypeI.tau 4 z := by exact_mod_cast divisor_le_tau_four z
    exact hw.trans (hd.trans (by nlinarith [(Nat.cast_nonneg (u.divisors.card) : (0 : ℝ) ≤ u.divisors.card), (Nat.cast_nonneg (z.divisors.card) : (0 : ℝ) ≤ z.divisors.card), (Nat.cast_nonneg (TypeI.tau 4 z) : (0 : ℝ) ≤ TypeI.tau 4 z)]))
  · simp

theorem normalized_coprime {x κ : ℝ} {g : ℕ → ℂ} {fa : ℕ} {ν : ℤ} {u z : ℕ}
    (h : normW x κ g (badModulus fa ν) u z ≠ 0) : Nat.Coprime z ν.natAbs := by
  have hc : 1 ≤ z ∧ Nat.Coprime z (badModulus fa ν) := by
    by_contra hn
    exact h (by simp [normW, hn])
  exact Nat.Coprime.of_dvd_right (by unfold badModulus; exact dvd_mul_left _ _) hc.2

theorem classXi_norm {m c : ℕ} {ξ : ℕ → ℂ} (hξ : ∀ n, ‖ξ n‖ ≤ 1) (n : ℕ) :
    ‖classXi m c ξ n‖ ≤ 1 := by
  unfold classXi
  split_ifs <;> simp_all

theorem classGamma_norm {m c : ℕ} {ν : ℤ} {γ : ℕ → ℂ} (hγ : ∀ n, ‖γ n‖ ≤ 1) (n : ℕ) :
    ‖classGamma m c ν γ n‖ ≤ 1 := by
  unfold classGamma
  split_ifs <;> simp_all

theorem unit_card (fa u : ℕ) : (units fa u).card = (fa*u).totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext c
  simp [units, Nat.coprime_comm]

theorem endpoints (x : ℝ) (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa)
    (hx : (ν.natAbs : ℝ)+2 ≤ x) :
    1 ≤ lower x fa ν ∧ (upper x fa ν : ℝ) ≤ (4*(fa : ℝ))*x := by
  have hx0 : 0 ≤ x := by have hm : (0 : ℝ) ≤ ν.natAbs := Nat.cast_nonneg _; linarith
  have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
  have hfaI : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
  have hfloor : ν.natAbs+2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfloorI : (ν.natAbs : ℤ)+2 ≤ ⌊x⌋₊ := by exact_mod_cast hfloor
  have hνlow : -(ν.natAbs : ℤ) ≤ ν := by rw [Int.natCast_natAbs]; exact neg_abs_le _
  have hloZ : 1 ≤ (fa : ℤ)*(⌊x⌋₊+1)+ν := by
    have hf0 : (0 : ℤ) ≤ ⌊x⌋₊ := by positivity
    nlinarith
  constructor
  · unfold lower; omega
  · unfold upper
    by_cases ht : 0 ≤ (fa : ℤ)*⌊2*x⌋₊+ν
    · have heq : (((((fa : ℤ)*⌊2*x⌋₊+ν).toNat : ℕ) : ℝ)) =
          (fa : ℝ)*(⌊2*x⌋₊ : ℝ)+(ν : ℝ) := by
        have h := Int.toNat_of_nonneg ht
        exact_mod_cast h
      rw [heq]
      have hf := Nat.floor_le (by positivity : 0 ≤ 2*x)
      have hνup : (ν : ℝ) ≤ ν.natAbs := by
        have hi : ν ≤ (ν.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self ν
        have hr := (Int.cast_le (R := ℝ)).mpr hi
        simpa only [Int.cast_natCast] using hr
      nlinarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg fa)]
    · have hz : ((fa : ℤ)*⌊2*x⌋₊+ν).toNat = 0 := by omega
      rw [hz]; push_cast; positivity

end CofClassError984
