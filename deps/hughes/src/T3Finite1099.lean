import T3Grid1099
import T3Point1099
noncomputable section
open Finset Real Dirty EngineEnd Cof2T3 Cof2Plan
namespace CofT3Finite1099
open CofT3Grid1099 CofT3Point1099

lemma factor_sum (S : Finset ℕ) (F : ℕ → ℝ) :
    (∑ p ∈ S.biUnion Nat.divisorsAntidiagonal, F (p.1*p.2)) =
      ∑ n ∈ S, (n.divisors.card:ℝ)*F n := by
  classical
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro n hn
    calc
      _ = ∑ p ∈ n.divisorsAntidiagonal, F n := by
        apply sum_congr rfl
        intro p hp
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
      _ = (n.divisorsAntidiagonal.card:ℝ)*F n := by simp
      _ = _ := by rw [← Nat.map_div_right_divisors, card_map]
  · intro n hn m hm hnm
    apply disjoint_left.mpr
    intro p hpn hpm
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hpn).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hpm).1)

lemma strip_finite (c θ Cflat x κ : ℝ) (J fa : ℕ) (ν : ℤ) (X : Data) (ξ γ : ℕ → ℂ)
    (hc : 2 ≤ c) (hCF : 0 < Cflat) (hx : exp 2 ≤ x) (hνx : (ν.natAbs:ℝ)+1 ≤ x)
    (hJ : 2 ≤ J) (hfa : 1 ≤ fa) (hB : BandHyp c θ Cflat x X)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) :
    ‖Strip X ξ γ fa ν x κ J‖ ≤ log (2*x) *
      ((∑ n ∈ Ioc ⌊x⌋₊ ⌊x+x/(J:ℝ)⌋₊, (n.divisors.card:ℝ) *
        ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)) +
       (∑ n ∈ Ioc ⌊2*x-2*x/(J:ℝ)⌋₊ ⌊2*x⌋₊, (n.divisors.card:ℝ) *
        ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ))) := by
  classical
  have hx0 : 0 < x := (exp_pos 2).trans_le hx
  have hx1 : 1 < x := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).trans_le hx
  have hL : 1 < log x := by
    have h : 2 ≤ log x := by simpa using log_le_log (exp_pos 2) hx
    linarith
  have hdis := (bands_of c θ Cflat x hc hCF hL X hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).2.1
  let W1 := Ioc ⌊x⌋₊ ⌊x+x/(J:ℝ)⌋₊
  let W2 := Ioc ⌊2*x-2*x/(J:ℝ)⌋₊ ⌊2*x⌋₊
  let T := (Pairs x).filter (fun p : ℕ × ℕ => ¬ Cof2T3.Inner x J p.1 p.2)
  let F : ℕ → ℝ := fun n => ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)
  have hJr : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ2 : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hY2 : 0 ≤ 2*x-2*x/(J:ℝ) := by
    have h := (div_le_iff₀ hJr).mpr (by nlinarith : 2*x ≤ (2*x)*(J:ℝ))
    linarith
  have hsub : T ⊆ (W1 ∪ W2).biUnion Nat.divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hpp, hout⟩ := mem_filter.mp hp
    obtain ⟨hd,hk,hnlo,hnhi⟩ := pair_facts x p hx0.le hpp
    apply mem_biUnion.mpr
    refine ⟨p.1*p.2, ?_, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by nlinarith⟩⟩
    rcases outside_windows x J p.1 p.2 hx0 (by omega) hd hk hout with h | h
    · apply mem_union.mpr; left
      apply mem_Ioc.mpr
      constructor
      · exact (Nat.floor_lt hx0.le).mpr hnlo
      · apply Nat.le_floor
        have hh : rho J * x = x + x/(J:ℝ) := by dsimp [rho]; ring
        rw [hh] at h
        exact h
    · apply mem_union.mpr; right
      apply mem_Ioc.mpr
      constructor
      · apply (Nat.floor_lt hY2).mpr
        have hr : 0 < rho J := by unfold rho; positivity
        have h1 := (div_lt_iff₀ hr).mp h
        have heq : (2*x-2*x/(J:ℝ))*rho J ≤ 2*x := by
          unfold rho
          field_simp
          nlinarith [sq_nonneg (x:ℝ)]
        have h2 : (2*x-2*x/(J:ℝ))*rho J < ((p.1*p.2:ℕ):ℝ)*rho J := heq.trans_lt h1
        exact (mul_lt_mul_iff_left₀ hr).mp (by nlinarith [h2])
      · exact Nat.le_floor hnhi
  have hterm : ∀ p ∈ T, ‖term X ξ γ fa ν x κ p.1 p.2‖ ≤ log (2*x)*F (p.1*p.2) := by
    intro p hp
    obtain ⟨hd,hk,hnlo,hnhi⟩ := pair_facts x p hx0.le (mem_filter.mp hp).1
    have hn0 : 0 < (p.1*p.2:ℕ) := by nlinarith
    have hfaR : (1:ℝ) ≤ fa := by exact_mod_cast hfa
    have hν : -(ν.natAbs:ℝ) ≤ (ν:ℝ) := by exact_mod_cast (by simpa only [Int.natCast_natAbs] using neg_abs_le ν : -(ν.natAbs:ℤ) ≤ ν)
    have hpos : (0:ℤ) < (fa:ℤ)*(p.1*p.2:ℕ)+ν := by
      have hn : (0:ℝ) ≤ (p.1*p.2:ℕ) := by positivity
      have h : (0:ℝ) < (fa:ℝ)*(p.1*p.2:ℕ)+ν := by nlinarith
      exact_mod_cast h
    have hN : 1 ≤ ((fa:ℤ)*(p.1*p.2:ℕ)+ν).toNat := Int.pos_iff_toNat_pos.mp hpos
    have hkhi : (p.2:ℝ) ≤ 2*x := by
      have hdR : (1:ℝ) ≤ p.1 := by exact_mod_cast hd
      have hkR : (0:ℝ) ≤ p.2 := by positivity
      push_cast at hnhi
      nlinarith
    have hk0 : (0:ℝ) < p.2 := by exact_mod_cast (by omega : 0 < p.2)
    exact (term_bound X ξ γ fa ν x κ p.1 p.2 hdis hξ hγ hN).trans
      (mul_le_mul_of_nonneg_right (log_le_log hk0 hkhi) (Nat.cast_nonneg _))
  have hweight : ∀ p : ℕ × ℕ, 0 ≤ log (2*x)*F (p.1*p.2) := by
    intro p
    exact mul_nonneg (log_nonneg (by linarith)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ p ∈ T, log (2*x)*F (p.1*p.2) := (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ ≤ ∑ p ∈ (W1 ∪ W2).biUnion Nat.divisorsAntidiagonal, log (2*x)*F (p.1*p.2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hweight p)
    _ = log (2*x) * (∑ n ∈ W1 ∪ W2, (n.divisors.card:ℝ)*F n) := by
      rw [← mul_sum, factor_sum]
    _ ≤ log (2*x) * ((∑ n ∈ W1, (n.divisors.card:ℝ)*F n) + (∑ n ∈ W2, (n.divisors.card:ℝ)*F n)) := by
      apply mul_le_mul_of_nonneg_left _ (log_nonneg (by linarith))
      have hh := sum_union_inter (s₁ := W1) (s₂ := W2) (f := fun n => (n.divisors.card:ℝ)*F n)
      have hn : 0 ≤ ∑ n ∈ W1 ∩ W2, (n.divisors.card:ℝ)*F n :=
        sum_nonneg (fun n _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      linarith

end CofT3Finite1099
