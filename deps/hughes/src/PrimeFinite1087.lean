import Cof2Plan

namespace PrimePower1087
open Dirty EngineEnd Finset

lemma norm_sig (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

lemma norm_fb (X : Data) (ξ γ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1)
    (hγ : ∀ n, ‖γ n‖ ≤ 1) (N : ℕ) :
    ‖TypeI.Fb X (sig ξ) γ N‖ ≤ (Fintype.card (Tup X) : ℝ) := by
  classical
  unfold TypeI.Fb
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : Tup X, ‖if TypeI.av a ∣ N then sig ξ (TypeI.av a) * γ (N / TypeI.av a) else 0‖
      ≤ ∑ _a : Tup X, (1 : ℝ) := by
        apply sum_le_sum
        intro a _
        split_ifs
        · rw [norm_mul]
          exact (mul_le_mul (norm_sig ξ hξ _) (hγ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
        · simp
    _ = _ := by simp

lemma tuple_bound (X : Data) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i, ∀ p ∈ P X i, (p : ℝ) ≤ B) :
    (Fintype.card (Tup X) : ℝ) ≤ B ^ X.K := by
  classical
  have hi (i : Fin X.K) : (Fintype.card {p : ℕ // p ∈ P X i} : ℝ) ≤ B := by
    rw [Fintype.card_coe]
    have hs : P X i ⊆ Icc 1 ⌊B⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le, (Nat.le_floor_iff hB).mpr (hb i p hp)⟩
    have hc : (P X i).card ≤ ⌊B⌋₊ := by simpa using card_le_card hs
    exact le_trans (by exact_mod_cast hc : ((P X i).card : ℝ) ≤ (⌊B⌋₊ : ℝ)) (Nat.floor_le hB)
  calc (Fintype.card (Tup X) : ℝ)
      = ∏ i : Fin X.K, (Fintype.card {p : ℕ // p ∈ P X i} : ℝ) := by
        rw [Fintype.card_pi, Nat.cast_prod]
    _ ≤ ∏ _i : Fin X.K, B := by
        exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hi i)
    _ = B ^ X.K := by simp

lemma band_bound {c θ Cflat x : ℝ} {X : Data} (h : Cof2Plan.BandHyp c θ Cflat x X) :
    (Fintype.card (Tup X) : ℝ) ≤ Real.exp ((X.K : ℝ) * Real.log x ^ θ) := by
  have hp (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
      (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := by
    have hm : p ∈ X.band i := (mem_filter.mp hp).1
    rw [h.1 i] at hm
    have hh := mem_range.mp (mem_filter.mp hm).1
    have hle : (p : ℝ) ≤ Real.exp (c * X.w i) := by
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hh)).trans (Nat.floor_le (Real.exp_pos _).le)
    exact hle.trans (Real.exp_le_exp.mpr (h.2.2.2 i))
  simpa [Real.exp_nat_mul] using tuple_bound X (Real.exp (Real.log x ^ θ)) (Real.exp_pos _).le hp

lemma power_dyadic_unique {x : ℝ} {p a b : ℕ} (hp : 2 ≤ p)
    (ha : x < (p ^ a : ℕ)) (ha' : (p ^ a : ℕ) ≤ 2 * x)
    (hb : x < (p ^ b : ℕ)) (hb' : (p ^ b : ℕ) ≤ 2 * x) : a = b := by
  have hstep (i j : ℕ) (hij : i < j) : 2 * p ^ i ≤ p ^ j := by
    calc 2 * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right _ hp
      _ = p ^ (i+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hij
  rcases lt_trichotomy a b with hab | hab | hab
  · have hh : (2 : ℝ) * (p ^ a : ℕ) ≤ (p ^ b : ℕ) := by exact_mod_cast hstep a b hab
    linarith
  · exact hab
  · have hh : (2 : ℝ) * (p ^ b : ℕ) ≤ (p ^ a : ℕ) := by exact_mod_cast hstep b a hab
    linarith

lemma minFac_injective {x : ℝ} {n m : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hnx : x < (n : ℝ)) (hn2 : (n : ℝ) ≤ 2*x)
    (hmx : x < (m : ℝ)) (hm2 : (m : ℝ) ≤ 2*x)
    (heq : n.minFac = m.minFac) : n = m := by
  have hp : 2 ≤ n.minFac := (Nat.minFac_prime hn.ne_one).two_le
  have hn' := hn.minFac_pow_factorization_eq
  have hm' := hm.minFac_pow_factorization_eq
  rw [← heq] at hm'
  have ha : n.factorization n.minFac = m.factorization n.minFac :=
    power_dyadic_unique hp (by rw [hn']; exact hnx) (by rw [hn']; exact hn2)
      (by rw [hm']; exact hmx) (by rw [hm']; exact hm2)
  exact hn'.symm.trans ((congrArg (fun k => n.minFac ^ k) ha).trans hm')

lemma pp_nonneg (x κ : ℝ) (n : ℕ) : 0 ≤ Cof2Plan.pp x κ n := by
  classical
  unfold Cof2Plan.pp ArcsMS.RZ
  split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

lemma pp_le_log (x κ : ℝ) (n : ℕ) : Cof2Plan.pp x κ n ≤ Real.log n := by
  classical
  have h := @ArithmeticFunction.vonMangoldt_le_log n
  have h0 := @ArithmeticFunction.vonMangoldt_nonneg n
  unfold Cof2Plan.pp ArcsMS.RZ
  split_ifs
  · simpa using h0.trans h
  · simpa using h

lemma pp_support {x κ : ℝ} {n : ℕ} (h : Cof2Plan.pp x κ n ≠ 0) :
    IsPrimePow n ∧ (n.minFac : ℝ) ≤ Rough.Zc x κ := by
  classical
  have hv : ArithmeticFunction.vonMangoldt n ≠ 0 := by
    intro hv
    simp [Cof2Plan.pp, hv] at h
  refine ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv, ?_⟩
  have hr : ¬ ∀ p ∈ n.primeFactors, Rough.Zc x κ < (p : ℝ) := by
    intro hr
    simp only [Cof2Plan.pp, ArcsMS.RZ, ite_eq_left hr, sub_self, zero_mul] at h
    exact h rfl
  push Not at hr
  obtain ⟨p, hp, hpZ⟩ := hr
  have hf := Nat.mem_primeFactors.mp hp
  have hmin : (n.minFac : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.minFac_le_of_dvd hf.1.two_le hf.2.1
  exact hmin.trans hpZ

lemma pp_card (x κ : ℝ) (hx : 0 ≤ x) :
    (((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n => Cof2Plan.pp x κ n ≠ 0)).card : ℝ)
      ≤ Rough.Zc x κ := by
  classical
  let S := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n => Cof2Plan.pp x κ n ≠ 0)
  have inj : Set.InjOn Nat.minFac S := by
    intro n hn m hm hnm
    have hnn := mem_filter.mp hn
    have hmm := mem_filter.mp hm
    have hni := mem_Ioc.mp hnn.1
    have hmi := mem_Ioc.mp hmm.1
    exact minFac_injective (pp_support hnn.2).1 (pp_support hmm.2).1
      ((Nat.floor_lt hx).mp hni.1)
      ((by exact_mod_cast hni.2 : (n : ℝ) ≤ ⌊2*x⌋₊).trans (Nat.floor_le (by linarith)))
      ((Nat.floor_lt hx).mp hmi.1)
      ((by exact_mod_cast hmi.2 : (m : ℝ) ≤ ⌊2*x⌋₊).trans (Nat.floor_le (by linarith))) hnm
  have hs : S.image Nat.minFac ⊆ Icc 1 ⌊Rough.Zc x κ⌋₊ := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_Icc.mpr ⟨Nat.minFac_pos n,
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr (pp_support (mem_filter.mp hn).2).2⟩
  have hc : S.card ≤ ⌊Rough.Zc x κ⌋₊ := by
    calc S.card = (S.image Nat.minFac).card := (card_image_iff.mpr inj).symm
      _ ≤ (Icc 1 ⌊Rough.Zc x κ⌋₊).card := card_le_card hs
      _ = _ := by simp
  exact (by exact_mod_cast hc : (S.card : ℝ) ≤ ⌊Rough.Zc x κ⌋₊).trans
    (Nat.floor_le (Real.exp_pos _).le)

lemma finite_bound {c θ Cflat x κ : ℝ} (hx : 1 ≤ x) {X : Data}
    (hband : Cof2Plan.BandHyp c θ Cflat x X) (ξ γ : ℕ → ℂ)
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1) (fa : ℕ) (ν : ℤ) :
    ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.pp x κ)‖ ≤
      Rough.Zc x κ * Real.log (2*x) * Real.exp ((X.K : ℝ) * Real.log x ^ θ) := by
  classical
  let S := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n => Cof2Plan.pp x κ n ≠ 0)
  let f := fun n : ℕ => ((Cof2Plan.pp x κ n : ℝ) : ℂ) *
    TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)
  have heq : Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.pp x κ) = ∑ n ∈ S, f n := by
    unfold Cof2Plan.Sn
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnS
    have hz : Cof2Plan.pp x κ n = 0 := by
      by_contra hh
      exact hnS (mem_filter.mpr ⟨hn, hh⟩)
    simp [f, hz]
  have hlog : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hf (n : ℕ) (hn : n ∈ S) : ‖f n‖ ≤ Real.log (2*x) * (Fintype.card (Tup X) : ℝ) := by
    have hni := mem_Ioc.mp (mem_filter.mp hn).1
    have hn0 : (0 : ℝ) < n := by
      have := (Nat.floor_lt (by linarith : 0 ≤ x)).mp hni.1
      linarith
    have hnle : (n : ℝ) ≤ 2*x :=
      (by exact_mod_cast hni.2 : (n : ℝ) ≤ ⌊2*x⌋₊).trans (Nat.floor_le (by linarith))
    have hppl : Cof2Plan.pp x κ n ≤ Real.log (2*x) :=
      (pp_le_log x κ n).trans (Real.log_le_log hn0 hnle)
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pp_nonneg x κ n)]
    exact mul_le_mul hppl (norm_fb X ξ γ hξ hγ _) (norm_nonneg _) hlog
  calc ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.pp x κ)‖ = ‖∑ n ∈ S, f n‖ := congrArg norm heq
    _ ≤ ∑ n ∈ S, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Real.log (2*x) * (Fintype.card (Tup X) : ℝ) := sum_le_sum hf
    _ = (S.card : ℝ) * (Real.log (2*x) * (Fintype.card (Tup X) : ℝ)) := by simp
    _ ≤ Rough.Zc x κ * (Real.log (2*x) * (Fintype.card (Tup X) : ℝ)) :=
      mul_le_mul_of_nonneg_right (pp_card x κ (by linarith)) (by positivity)
    _ ≤ Rough.Zc x κ * (Real.log (2*x) * Real.exp ((X.K : ℝ) * Real.log x ^ θ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (band_bound hband) hlog) (Real.exp_pos _).le
    _ = _ := by ring

end PrimePower1087
