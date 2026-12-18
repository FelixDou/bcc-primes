import Cof2PlanB

/-!
# unit, part A: conjuncts (i), (ii) of `Cof2PlanB.ModelTypeI`, and `‖𝔉(N)‖ ≤ ω(N)^K`.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

/-- `e ↦ μ(e) 1_{every prime of e is ≤ w}`, multiplicative. -/
noncomputable def fw (w : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun e => if (∀ p ∈ e.primeFactors, (p : ℝ) ≤ w) then Cof2Plan.mu e else 0, by simp [Cof2Plan.mu]⟩

theorem fw_apply (w : ℝ) (e : ℕ) :
    fw w e = if (∀ p ∈ e.primeFactors, (p : ℝ) ≤ w) then Cof2Plan.mu e else 0 := rfl

theorem fw_mult (w : ℝ) : (fw w).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [fw_apply, Cof2Plan.mu], ?_⟩
  intro m n hm hn hmn
  have key : (∀ p ∈ (m * n).primeFactors, (p : ℝ) ≤ w) ↔
      (∀ p ∈ m.primeFactors, (p : ℝ) ≤ w) ∧ (∀ p ∈ n.primeFactors, (p : ℝ) ≤ w) := by
    rw [Nat.primeFactors_mul hm hn]
    constructor
    · intro h; exact ⟨fun p hp => h p (Finset.mem_union_left _ hp),
        fun p hp => h p (Finset.mem_union_right _ hp)⟩
    · rintro ⟨h1, h2⟩ p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact h1 p hp
      · exact h2 p hp
  simp only [fw_apply, Cof2Plan.mu]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]
  by_cases h1 : ∀ p ∈ m.primeFactors, (p : ℝ) ≤ w <;>
    by_cases h2 : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ w
  · rw [if_pos (key.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; push_cast; ring
  · rw [if_neg (fun h => h2 (key.1 h).2), if_pos h1, if_neg h2]; ring
  · rw [if_neg (fun h => h1 (key.1 h).1), if_neg h1]; ring
  · rw [if_neg (fun h => h1 (key.1 h).1), if_neg h1]; ring

theorem fw_prime (w : ℝ) {p : ℕ} (hp : p.Prime) : fw w p = if (p : ℝ) ≤ w then -1 else 0 := by
  rw [fw_apply, hp.primeFactors]
  simp [Cof2Plan.mu, ArithmeticFunction.moebius_apply_prime hp]

/-- `∑_{e ∣ n} μ(e) 1_{P⁺(e) ≤ w} = R_w(n)` for `n ≠ 0`. -/
theorem sum_fw (w : ℝ) {n : ℕ} (hn : n ≠ 0) : ∑ e ∈ n.divisors, fw w e = ArcsMS.RZ w n := by
  classical
  have h1 : ∑ e ∈ n.divisors with Squarefree e, fw w e = ∑ e ∈ n.divisors, fw w e := by
    apply Finset.sum_filter_of_ne
    intro e _ he
    by_contra hsq
    apply he
    rw [fw_apply, Cof2Plan.mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp
  have hT : (UniqueFactorizationMonoid.normalizedFactors n).toFinset = n.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  rw [← h1, Nat.sum_divisors_filter_squarefree hn, hT]
  have h2 : ∀ i ∈ n.primeFactors.powerset, fw w i.val.prod = ∏ p ∈ i, fw w p := by
    intro i hi
    have : i.val.prod = ∏ p ∈ i, p := by rw [Finset.prod_val]; rfl
    rw [this, (fw_mult w).map_prod_of_subset_primeFactors n i (Finset.mem_powerset.1 hi)]
  rw [Finset.sum_congr rfl h2, ← Finset.prod_one_add]
  have h3 : ∀ p ∈ n.primeFactors, 1 + fw w p = if w < (p : ℝ) then 1 else 0 := by
    intro p hp
    rw [fw_prime w (Nat.prime_of_mem_primeFactors hp)]
    by_cases h : (p : ℝ) ≤ w
    · rw [if_pos h, if_neg (not_lt.2 h)]; ring
    · rw [if_neg h, if_pos (lt_of_not_ge h)]; ring
  rw [Finset.prod_congr rfl h3, Finset.prod_boole]
  rfl

theorem M0_ne_one (fa : ℕ) (ν : ℤ) : Cof2Plan.M0 fa ν ≠ 1 := by
  intro h
  have := congrArg (· % 2) h
  simp [Cof2Plan.M0, Nat.mul_assoc, Nat.mul_mod_right] at this

open Classical in
/-- `R_w(n) = ∑_{e ∣ n, e ∣ P_𝔯(w)} μ(e)` for `(n, M0) = 1`. -/
theorem RZ_eq_sum (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ) (hcop : Nat.Coprime n (Cof2Plan.M0 fa ν)) :
    ArcsMS.RZ w n = ∑ e ∈ n.divisors, (if Cof2Plan.Pfr fa ν w e then Cof2Plan.mu e else 0) := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact M0_ne_one fa ν (Nat.coprime_zero_left _ |>.1 hcop)
  rw [← sum_fw w hn]
  apply Finset.sum_congr rfl
  intro e he
  have hce : Nat.Coprime e (Cof2Plan.M0 fa ν) :=
    Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors he) hcop
  rw [fw_apply]
  by_cases hsq : Squarefree e
  · by_cases hq : ∀ p ∈ e.primeFactors, (p : ℝ) ≤ w
    · rw [if_pos hq, if_pos (show Cof2Plan.Pfr fa ν w e from ⟨hsq, hce, hq⟩)]
    · rw [if_neg hq, if_neg (show ¬ Cof2Plan.Pfr fa ν w e from fun h => hq h.2.2)]
  · rw [if_neg (show ¬ Cof2Plan.Pfr fa ν w e from fun h => hsq h.1)]
    split_ifs
    · rw [Cof2Plan.mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    · rfl

open Classical in
/-- Conjunct (i). -/
theorem conj_i : ∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), Nat.Coprime n (Cof2Plan.M0 fa ν) →
    Cof2.Lw w n = Rough.cZ w * ∑ e ∈ n.divisors,
      (if Cof2Plan.Pfr fa ν w e then Cof2Plan.mu e else 0) := by
  intro fa ν w n hcop
  rw [Cof2.Lw, RZ_eq_sum fa ν w n hcop]

/-- Conjunct (ii). -/
theorem conj_ii : ∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), 1 ≤ fa → ν ≠ 0 → 1 ≤ n →
    ¬ Nat.Coprime n (Cof2Plan.M0 fa ν) → ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ w → Cof2.Lw w n = 0 := by
  intro fa ν w n hfa hν hn hnc hw
  obtain ⟨p, hp, hpn, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
  have hM : Cof2Plan.M0 fa ν ≠ 0 := by
    simp only [Cof2Plan.M0]
    have : ν.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hν
    positivity
  have hpM' : (p : ℝ) ≤ w :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hpM) hw
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩
  rw [Cof2.Lw, ArcsMS.RZ, if_neg (fun h => absurd (h p hpf) (not_lt.2 hpM'))]
  ring

theorem norm_sig_le {ξ : ℕ → ℂ} (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

/-- `‖𝔉(N)‖ ≤ ω(N)^K` for `N ≠ 0`: no band hypothesis is needed. -/
theorem norm_Fb_le (X : Data) {ξ γ : ℕ → ℂ} (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1)
    (N : ℕ) (hN : N ≠ 0) :
    ‖TypeI.Fb X (sig ξ) γ N‖ ≤ (N.primeFactors.card : ℝ) ^ X.K := by
  classical
  unfold TypeI.Fb
  calc ‖∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
          (if TypeI.av a ∣ N then sig ξ (TypeI.av a) * γ (N / TypeI.av a) else 0)‖
      ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, (if TypeI.av a ∣ N then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        split_ifs
        · rw [norm_mul]; exact mul_le_one₀ (norm_sig_le hξ _) (norm_nonneg _) (hγ _)
        · simp
    _ = ((univ.filter (fun a : (i : Fin X.K) → {p : ℕ // p ∈ P X i} => TypeI.av a ∣ N)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ ((Fintype.piFinset (fun i => univ.filter (fun p : {p : ℕ // p ∈ P X i} => p.1 ∣ N))).card : ℝ) := by
        exact_mod_cast card_le_card (by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          rw [Fintype.mem_piFinset]
          intro i
          simp only [mem_filter, mem_univ, true_and]
          exact (Finset.dvd_prod_of_mem (fun j => (a j).1) (mem_univ i)).trans ha)
    _ = ∏ i, ((univ.filter (fun p : {p : ℕ // p ∈ P X i} => p.1 ∣ N)).card : ℝ) := by
        rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ _i : Fin X.K, (N.primeFactors.card : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        have hmaps : ∀ p ∈ univ.filter (fun p : {p : ℕ // p ∈ P X i} => p.1 ∣ N),
            p.1 ∈ N.primeFactors := by
          intro p hp
          have hp' : p.1 ∣ N := (mem_filter.1 hp).2
          have hpr : p.1.Prime := (mem_filter.1 p.2).2
          exact Nat.mem_primeFactors.2 ⟨hpr, hp', hN⟩
        exact_mod_cast card_le_card_of_injOn (fun p : {p : ℕ // p ∈ P X i} => p.1)
          (fun p hp => hmaps p hp) (by intro p _ q _ h; exact Subtype.ext h)
    _ = (N.primeFactors.card : ℝ) ^ X.K := by simp

theorem two_pow_card_primeFactors_le (N : ℕ) (hN : N ≠ 0) : 2 ^ N.primeFactors.card ≤ N :=
  calc 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)

theorem card_primeFactors_le_log (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  have h2 : ((2 : ℝ) ^ N.primeFactors.card) ≤ (N : ℝ) := by
    exact_mod_cast two_pow_card_primeFactors_le N hN
  calc (N.primeFactors.card : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ N.primeFactors.card) := by
        rw [Real.log_pow]
    _ ≤ Real.log N := Real.log_le_log (by positivity) h2

end Trunc1085
