import Cof2VrB

/-!
# Fb1109: a proof of the frozen `Cof2VrB.FbMoment` (Cofactor2)

Route. `‖𝔉(N)‖ ≤ #{a : av a ∣ N}`. For a weight `G φ n = ∏_{p ∣ n} (1 + φ p)` (`φ ≥ 0`), `G` is
submultiplicative, `∑_{h ≤ K} G φ h ≤ K exp (∑_{p ≤ K} φ p / p)` (subset expansion), hence
`∑_{N ≤ Y} ‖𝔉(N)‖ G φ N ≤ Y M ∏_i ∑_{p ∈ P_i} (1 + φ p)/p`. The first moment is `φ p = 3/p` (`M = e^3`);
the second uses `g(N) T_w(N) ≤ G φ_w N / w` with `1 + φ_w p = (1 + 3/p)(1 + w 1_{p > w}/p)` (`M = e^8`).
The band sums are bounded by `5/2 V_i + 5 ≤ 5/2 |v1| + 5` with `V_i ≤ v1` from `VIn`.
-/

namespace Fb1109

open Finset Dirty EngineEnd

/-- `G φ n = ∏_{p ∣ n} (1 + φ p)`. -/
noncomputable def G (φ : ℕ → ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + φ p)

theorem one_le_prod_of (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℝ) = ∏ i ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

theorem G_one_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (n : ℕ) : 1 ≤ G φ n :=
  one_le_prod_of _ _ (fun p _ => by linarith [hφ p])

theorem G_nonneg (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (n : ℕ) : 0 ≤ G φ n :=
  le_trans zero_le_one (G_one_le φ hφ n)

theorem G_mul_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (m n : ℕ) : G φ (m * n) ≤ G φ m * G φ n := by
  unfold G
  have h1 : ∀ p, 1 ≤ 1 + φ p := fun p => by linarith [hφ p]
  have hsub : (m * n).primeFactors ⊆ m.primeFactors ∪ n.primeFactors := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hm0 : m ≠ 0 := fun h => by simp [h] at hp'
    have hn0 : n ≠ 0 := fun h => by simp [h] at hp'
    rw [Nat.primeFactors_mul hm0 hn0] at hp
    exact hp
  have hU0 : 0 ≤ ∏ p ∈ m.primeFactors ∪ n.primeFactors, (1 + φ p) :=
    le_trans zero_le_one (one_le_prod_of _ _ (fun p _ => h1 p))
  calc ∏ p ∈ (m * n).primeFactors, (1 + φ p)
      ≤ ∏ p ∈ m.primeFactors ∪ n.primeFactors, (1 + φ p) := by
        rw [← Finset.prod_sdiff hsub]
        have h0 : 0 ≤ ∏ p ∈ (m * n).primeFactors, (1 + φ p) :=
          le_trans zero_le_one (one_le_prod_of _ _ (fun p _ => h1 p))
        exact le_mul_of_one_le_left h0 (one_le_prod_of _ _ (fun p _ => h1 p))
    _ ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, (1 + φ p)) *
          ∏ p ∈ m.primeFactors ∩ n.primeFactors, (1 + φ p) :=
        le_mul_of_one_le_right hU0 (one_le_prod_of _ _ (fun p _ => h1 p))
    _ = (∏ p ∈ m.primeFactors, (1 + φ p)) * ∏ p ∈ n.primeFactors, (1 + φ p) :=
        Finset.prod_union_inter

theorem G_prod_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    G φ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, G φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [G]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc G φ (f a * ∏ i ∈ s, f i) ≤ G φ (f a) * G φ (∏ i ∈ s, f i) := G_mul_le φ hφ _ _
      _ ≤ G φ (f a) * ∏ i ∈ s, G φ (f i) := mul_le_mul_of_nonneg_left ih (G_nonneg φ hφ _)

theorem G_prime (φ : ℕ → ℝ) (p : ℕ) (hp : p.Prime) : G φ p = 1 + φ p := by
  unfold G
  rw [Nat.Prime.primeFactors hp, Finset.prod_singleton]

/-- Subset expansion of `G φ n`, dominated by the subsets of the primes `≤ K` whose product divides `n`. -/
theorem expand_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (K n : ℕ) (hn : n ∈ Icc 1 K) :
    G φ n ≤ ∑ T ∈ ((Icc 1 K).filter Nat.Prime).powerset,
        (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, φ p else 0) := by
  unfold G
  rw [Finset.prod_one_add]
  have hsub : n.primeFactors ⊆ (Icc 1 K).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_Icc] at hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_lt.le, le_trans (Nat.le_of_mem_primeFactors hp) hn.2⟩, hpp⟩
  have hF : ∀ T : Finset ℕ, 0 ≤ ∏ p ∈ T, φ p := fun T => Finset.prod_nonneg (fun p _ => hφ p)
  calc ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, φ p
      = ∑ T ∈ n.primeFactors.powerset, (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, φ p else 0) := by
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hT' := Finset.mem_powerset.mp hT
        have hdvd : (∏ p ∈ T, p) ∣ n := by
          refine Finset.prod_primes_dvd n (fun a ha => ?_) (fun a ha => ?_)
          · exact (Nat.prime_of_mem_primeFactors (hT' ha)).prime
          · exact Nat.dvd_of_mem_primeFactors (hT' ha)
        simp only [hdvd, ↓reduceIte]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hsub) (fun T _ _ => ?_)
        split_ifs
        · exact hF T
        · exact le_refl 0

theorem sum_ite_dvd (d K : ℕ) (c : ℝ) :
    ∑ h ∈ Icc 1 K, (if d ∣ h then c else 0) = ((K / d : ℕ) : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hI : Icc 1 K = Ioc 0 K := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div K d]

/-- The mean of `G φ`: `∑_{h ≤ K} G φ h ≤ K exp (∑_{p ≤ K} φ p / p)`. -/
theorem mean_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (K : ℕ) :
    ∑ h ∈ Icc 1 K, G φ h ≤ (K : ℝ) * Real.exp (∑ p ∈ (Icc 1 K).filter Nat.Prime, φ p / (p : ℝ)) := by
  set P := (Icc 1 K).filter Nat.Prime with hP
  have hPp : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) := fun p hp => by
    have := (Finset.mem_filter.mp hp).2.pos; exact_mod_cast this
  have hF : ∀ T : Finset ℕ, 0 ≤ ∏ p ∈ T, φ p := fun T => Finset.prod_nonneg (fun p _ => hφ p)
  calc ∑ h ∈ Icc 1 K, G φ h
      ≤ ∑ h ∈ Icc 1 K, ∑ T ∈ P.powerset, (if (∏ p ∈ T, p) ∣ h then ∏ p ∈ T, φ p else 0) :=
        Finset.sum_le_sum (fun h hh => expand_le φ hφ K h hh)
    _ = ∑ T ∈ P.powerset, ∑ h ∈ Icc 1 K, (if (∏ p ∈ T, p) ∣ h then ∏ p ∈ T, φ p else 0) :=
        Finset.sum_comm
    _ = ∑ T ∈ P.powerset, ((K / ∏ p ∈ T, p : ℕ) : ℝ) * ∏ p ∈ T, φ p := by
        refine Finset.sum_congr rfl (fun T _ => sum_ite_dvd _ K _)
    _ ≤ ∑ T ∈ P.powerset, (K : ℝ) * ∏ p ∈ T, (φ p / (p : ℝ)) := by
        refine Finset.sum_le_sum (fun T hT => ?_)
        have h1 : ((K / ∏ p ∈ T, p : ℕ) : ℝ) ≤ (K : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := Nat.cast_div_le
        have h2 : ∏ p ∈ T, (φ p / (p : ℝ)) = (∏ p ∈ T, φ p) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
          rw [Finset.prod_div_distrib, Nat.cast_prod]
        rw [h2]
        calc ((K / ∏ p ∈ T, p : ℕ) : ℝ) * ∏ p ∈ T, φ p
            ≤ (K : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) * ∏ p ∈ T, φ p := mul_le_mul_of_nonneg_right h1 (hF T)
          _ = _ := by ring
    _ = (K : ℝ) * ∏ p ∈ P, (1 + φ p / (p : ℝ)) := by
        rw [Finset.prod_one_add, Finset.mul_sum]
    _ ≤ (K : ℝ) * Real.exp (∑ p ∈ P, φ p / (p : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have := hφ p; have := hPp p hp; positivity
        · have := Real.add_one_le_exp (φ p / (p : ℝ)); linarith

theorem tele (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega), ih h0]
      have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [show (m : ℝ) + 1 - 1 = m by ring]
      field_simp
      ring

theorem tele_le (K : ℕ) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; simp
  · rw [tele K h0]
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

theorem tele_from (m : ℕ) (hm : 1 ≤ m) (K : ℕ) :
    ∑ k ∈ Icc (m + 1) K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (m : ℝ) := by
  rcases le_or_gt m K with hmK | hmK
  · have key : ∀ K, m ≤ K →
        ∑ k ∈ Icc (m + 1) K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / (m : ℝ) - 1 / (K : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => rw [Finset.Icc_eq_empty (by omega)]; simp
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [show (n : ℝ) + 1 - 1 = n by ring]
        field_simp
        ring
    rw [key K hmK]
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

theorem inv_sq_le (k : ℕ) (hk : 2 ≤ k) : (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (k : ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem sq_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        Finset.sum_le_sum (fun p hp => inv_sq_le p (hS p hp))
    _ ≤ ∑ k ∈ Icc 2 (S.sup id), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun k hk _ => ?_)
        · simp only [Finset.mem_Icc]
          exact ⟨hS p hp, Finset.le_sup (f := id) hp⟩
        · simp only [Finset.mem_Icc] at hk
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          have : (0 : ℝ) < (k : ℝ) := by linarith
          positivity
    _ ≤ 1 := tele_le _

theorem sq_tail_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) (w : ℝ) (hw : 2 ≤ w) :
    ∑ p ∈ S.filter (fun p : ℕ => w < (p : ℝ)), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / w := by
  set m := ⌊w⌋₊ with hm
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hw)
  have hmw : w < (m : ℝ) + 1 := Nat.lt_floor_add_one w
  calc ∑ p ∈ S.filter (fun p : ℕ => w < (p : ℝ)), (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ p ∈ S.filter (fun p : ℕ => w < (p : ℝ)), (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        Finset.sum_le_sum (fun p hp => inv_sq_le p (hS p (Finset.mem_filter.mp hp).1))
    _ ≤ ∑ k ∈ Icc (m + 1) (S.sup id), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun k hk _ => ?_)
        · have hp' := Finset.mem_filter.mp hp
          simp only [Finset.mem_Icc]
          refine ⟨?_, Finset.le_sup (f := id) hp'.1⟩
          have : m < p := (Nat.floor_lt (by linarith)).mpr hp'.2
          omega
        · simp only [Finset.mem_Icc] at hk
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          have : (0 : ℝ) < (k : ℝ) := by linarith
          positivity
    _ ≤ 1 / (m : ℝ) := tele_from m (by omega) _
    _ ≤ 2 / w := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        rw [div_le_div_iff₀ hm0 (by linarith)]
        linarith

theorem one_add_sum_le_prod (x : ℕ → ℝ) : ∀ s : Finset ℕ, (∀ i ∈ s, 0 ≤ x i) →
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hx
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    nlinarith

theorem norm_Fb_le (X : Data) (ξ γ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1) (N : ℕ) :
    ‖TypeI.Fb X (sig ξ) γ N‖ ≤
      ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, (if TypeI.av a ∣ N then (1 : ℝ) else 0) := by
  unfold TypeI.Fb
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun a _ => ?_))
  split_ifs with h
  · rw [norm_mul]
    have h1 : ‖sig ξ (TypeI.av a)‖ ≤ 1 := by
      unfold sig
      rw [norm_prod]
      calc ∏ p ∈ (TypeI.av a).primeFactors, ‖ξ p‖ ≤ ∏ p ∈ (TypeI.av a).primeFactors, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hξ p)
        _ = 1 := Finset.prod_const_one
    have h2 := hγ (N / TypeI.av a)
    calc ‖sig ξ (TypeI.av a)‖ * ‖γ (N / TypeI.av a)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  · simp

theorem sum_mult_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (M : ℝ)
    (hM : ∀ K : ℕ, ∑ h ∈ Icc 1 K, G φ h ≤ (K : ℝ) * M) (A K : ℕ) (hA : 0 < A) :
    ∑ N ∈ Icc 1 K, (if A ∣ N then G φ N else 0) ≤ G φ A * ((K / A : ℕ) : ℝ) * M := by
  rw [← Finset.sum_filter]
  have hsub : (Icc 1 K).filter (fun n => A ∣ n) ⊆ (Icc 1 (K / A)).image (fun m => A * m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hn
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    simp only [Finset.mem_Icc]
    refine ⟨hk, ?_⟩
    rw [Nat.le_div_iff_mul_le hA, Nat.mul_comm]
    exact h2
  calc ∑ n ∈ (Icc 1 K).filter (fun n => A ∣ n), G φ n
      ≤ ∑ n ∈ (Icc 1 (K / A)).image (fun m => A * m), G φ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => G_nonneg φ hφ i)
    _ = ∑ m ∈ Icc 1 (K / A), G φ (A * m) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hA hab
    _ ≤ ∑ m ∈ Icc 1 (K / A), G φ A * G φ m :=
        Finset.sum_le_sum (fun m _ => G_mul_le φ hφ A m)
    _ = G φ A * ∑ m ∈ Icc 1 (K / A), G φ m := by rw [Finset.mul_sum]
    _ ≤ G φ A * (((K / A : ℕ) : ℝ) * M) := mul_le_mul_of_nonneg_left (hM _) (G_nonneg φ hφ A)
    _ = G φ A * ((K / A : ℕ) : ℝ) * M := by ring

/-- The weighted first moment of `𝔉` against `G φ`. -/
theorem moment_le (X : Data) (ξ γ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1)
    (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (M : ℝ) (hM : ∀ K : ℕ, ∑ h ∈ Icc 1 K, G φ h ≤ (K : ℝ) * M)
    (Y : ℝ) (hY : 0 ≤ Y) :
    ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * G φ N ≤
      Y * M * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) := by
  set K := ⌊Y⌋₊ with hK
  have hM0 : 0 ≤ M := by
    have h := hM 1
    have hG1 : G φ 1 = 1 := by simp [G]
    simp only [Finset.Icc_self, Finset.sum_singleton, hG1, Nat.cast_one, one_mul] at h
    linarith
  have hKY : (K : ℝ) ≤ Y := Nat.floor_le hY
  have hA : ∀ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, 0 < TypeI.av a := by
    intro a
    unfold TypeI.av
    exact Finset.prod_pos (fun i _ => (Finset.mem_filter.mp (a i).2).2.pos)
  calc ∑ N ∈ Icc 1 K, ‖TypeI.Fb X (sig ξ) γ N‖ * G φ N
      ≤ ∑ N ∈ Icc 1 K, (∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
            (if TypeI.av a ∣ N then (1 : ℝ) else 0)) * G φ N :=
        Finset.sum_le_sum (fun N _ =>
          mul_le_mul_of_nonneg_right (norm_Fb_le X ξ γ hξ hγ N) (G_nonneg φ hφ N))
    _ = ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, ∑ N ∈ Icc 1 K,
            (if TypeI.av a ∣ N then G φ N else 0) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun N _ => ?_))
        split_ifs <;> simp
    _ ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
          G φ (TypeI.av a) * (Y / (TypeI.av a : ℝ)) * M := by
        refine Finset.sum_le_sum (fun a _ => le_trans (sum_mult_le φ hφ M hM _ K (hA a)) ?_)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (G_nonneg φ hφ _)) hM0
        have hA' : (0 : ℝ) < (TypeI.av a : ℝ) := by exact_mod_cast hA a
        calc ((K / TypeI.av a : ℕ) : ℝ) ≤ (K : ℝ) / (TypeI.av a : ℝ) := Nat.cast_div_le
          _ ≤ Y / (TypeI.av a : ℝ) := div_le_div_of_nonneg_right hKY hA'.le
    _ ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
          Y * M * ∏ i, (1 + φ (a i).1) / ((a i).1 : ℝ) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hG := G_prod_le φ hφ (Finset.univ : Finset (Fin X.K)) (fun i => (a i).1)
        have hpr : ∀ i, G φ (a i).1 = 1 + φ (a i).1 :=
          fun i => G_prime φ _ (Finset.mem_filter.mp (a i).2).2
        have hav : (TypeI.av a : ℝ) = ∏ i, ((a i).1 : ℝ) := by
          rw [TypeI.av, Nat.cast_prod]
        have hA' : (0 : ℝ) < (TypeI.av a : ℝ) := by exact_mod_cast hA a
        rw [Finset.prod_div_distrib, ← hav]
        have hG' : G φ (TypeI.av a) ≤ ∏ i, (1 + φ (a i).1) := by
          calc G φ (TypeI.av a) ≤ ∏ i, G φ (a i).1 := hG
            _ = ∏ i, (1 + φ (a i).1) := Finset.prod_congr rfl (fun i _ => hpr i)
        calc G φ (TypeI.av a) * (Y / (TypeI.av a : ℝ)) * M
            = Y * M * (G φ (TypeI.av a) / (TypeI.av a : ℝ)) := by ring
          _ ≤ Y * M * ((∏ i, (1 + φ (a i).1)) / (TypeI.av a : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hY hM0)
            exact div_le_div_of_nonneg_right hG' hA'.le
    _ = Y * M * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        have hc : ∀ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) =
            ∑ p : {p : ℕ // p ∈ P X i}, (1 + φ p.1) / (p.1 : ℝ) :=
          fun i => (Finset.sum_coe_sort (P X i) (fun p => (1 + φ p) / (p : ℝ))).symm
        simp_rw [hc]
        rw [Fintype.prod_sum]

/-- The frozen `Cof2VrB.FbMoment`. -/
theorem fbMoment : Cof2VrB.FbMoment := by
  intro hV c θ K0 hc Cflat hCflat
  obtain ⟨v0, v1, W0, hv0, hV'⟩ := hV c hc
  set B : ℝ := 5 / 2 * |v1| + 5 with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨Real.exp 8 * B ^ K0, Real.exp (Real.exp (|W0| / Cflat)),
    mul_nonneg (Real.exp_pos 8).le (pow_nonneg hB0 K0), ?_⟩
  intro x hx X hXK ξ γ hBand hξ hγ Y w hY hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hBand
  have hY0 : 0 ≤ Y := by linarith
  have hw0 : 0 < w := by linarith
  -- (VIn) band masses
  have hVb : ∀ i : Fin X.K, Vb X i ≤ v1 := by
    intro i
    have hlx : Real.exp (|W0| / Cflat) ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    have hllx : |W0| / Cflat ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos _) hlx
      rwa [Real.log_exp] at this
    have hW : W0 ≤ X.w i := by
      have h1 : |W0| ≤ Cflat * Real.log (Real.log x) := by
        rw [div_le_iff₀ hCflat] at hllx
        linarith [mul_comm Cflat (Real.log (Real.log x))]
      linarith [le_abs_self W0, hb3 i]
    exact (hV' X i (hb1 i) hW).2
  have hPp : ∀ i : Fin X.K, ∀ p ∈ P X i, 2 ≤ p := fun i p hp => (Finset.mem_filter.mp hp).2.two_le
  -- the first weight
  set φg : ℕ → ℝ := fun p => 3 / (p : ℝ) with hφg
  have hφg0 : ∀ p, 0 ≤ φg p := fun p => by simp only [hφg]; positivity
  have hMg : ∀ K : ℕ, ∑ h ∈ Icc 1 K, G φg h ≤ (K : ℝ) * Real.exp 3 := by
    intro K
    refine le_trans (mean_le φg hφg0 K) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K))
    refine Real.exp_le_exp.mpr ?_
    calc ∑ p ∈ (Icc 1 K).filter Nat.Prime, φg p / (p : ℝ)
        = ∑ p ∈ (Icc 1 K).filter Nat.Prime, 3 * (1 / ((p : ℝ) ^ 2)) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          simp only [hφg]; ring
      _ = 3 * ∑ p ∈ (Icc 1 K).filter Nat.Prime, (1 / ((p : ℝ) ^ 2)) := by rw [Finset.mul_sum]
      _ ≤ 3 * 1 := mul_le_mul_of_nonneg_left
          (sq_sum_le _ (fun p hp => (Finset.mem_filter.mp hp).2.two_le)) (by norm_num)
      _ = 3 := by ring
  have hbandg : ∀ i : Fin X.K, ∑ p ∈ P X i, (1 + φg p) / (p : ℝ) ≤ B := by
    intro i
    calc ∑ p ∈ P X i, (1 + φg p) / (p : ℝ) ≤ ∑ p ∈ P X i, 5 / 2 * (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPp i p hp
          have h3 : 3 / (p : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
          simp only [hφg]
          rw [div_eq_mul_one_div (1 + 3 / (p : ℝ))]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 5 / 2 * ∑ p ∈ P X i, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 5 / 2 * |v1| := mul_le_mul_of_nonneg_left (le_trans (hVb i) (le_abs_self v1)) (by norm_num)
      _ ≤ B := by rw [hB]; linarith
  -- the second weight
  set u : ℕ → ℝ := fun p => if w < (p : ℝ) then 1 / (p : ℝ) else 0 with hu
  have hu0 : ∀ p, 0 ≤ u p := fun p => by simp only [hu]; split_ifs <;> positivity
  set φw : ℕ → ℝ := fun p => (1 + 3 / (p : ℝ)) * (1 + w * u p) - 1 with hφw
  have hφw0 : ∀ p, 0 ≤ φw p := by
    intro p
    simp only [hφw]
    have h1 : (1 : ℝ) ≤ 1 + 3 / (p : ℝ) := by
      have : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
      linarith
    have h2 : (1 : ℝ) ≤ 1 + w * u p := by
      have := mul_nonneg hw0.le (hu0 p)
      linarith
    nlinarith
  have hterm : ∀ p : ℕ, 2 ≤ p → φw p / (p : ℝ) ≤
      3 * (1 / (p : ℝ) ^ 2) + 5 / 2 * w * (if w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpne : (p : ℝ) ≠ 0 := hp0.ne'
    have h3 : 3 / (p : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    simp only [hφw, hu]
    split_ifs with hwp
    · have e : ((1 + 3 / (p : ℝ)) * (1 + w * (1 / (p : ℝ))) - 1) / (p : ℝ) =
          3 * (1 / (p : ℝ) ^ 2) + (1 + 3 / (p : ℝ)) * w * (1 / (p : ℝ) ^ 2) := by
        field_simp
        ring
      rw [e]
      have : (1 + 3 / (p : ℝ)) * w * (1 / (p : ℝ) ^ 2) ≤ 5 / 2 * w * (1 / (p : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hw0.le
      linarith
    · have e : ((1 + 3 / (p : ℝ)) * (1 + w * 0) - 1) / (p : ℝ) = 3 * (1 / (p : ℝ) ^ 2) := by
        field_simp
        ring
      rw [e]
      simp
  have hMw : ∀ K : ℕ, ∑ h ∈ Icc 1 K, G φw h ≤ (K : ℝ) * Real.exp 8 := by
    intro K
    refine le_trans (mean_le φw hφw0 K) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K))
    refine Real.exp_le_exp.mpr ?_
    have hS2 : ∀ p ∈ (Icc 1 K).filter Nat.Prime, 2 ≤ p :=
      fun p hp => (Finset.mem_filter.mp hp).2.two_le
    calc ∑ p ∈ (Icc 1 K).filter Nat.Prime, φw p / (p : ℝ)
        ≤ ∑ p ∈ (Icc 1 K).filter Nat.Prime, (3 * (1 / (p : ℝ) ^ 2) +
            5 / 2 * w * (if w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)) :=
          Finset.sum_le_sum (fun p hp => hterm p (hS2 p hp))
      _ = 3 * ∑ p ∈ (Icc 1 K).filter Nat.Prime, 1 / (p : ℝ) ^ 2 +
            5 / 2 * w * ∑ p ∈ ((Icc 1 K).filter Nat.Prime).filter (fun p : ℕ => w < (p : ℝ)),
              1 / (p : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_filter (fun p : ℕ => w < (p : ℝ))]
      _ ≤ 3 * 1 + 5 / 2 * w * (2 / w) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (sq_sum_le _ hS2) (by norm_num)) ?_
          exact mul_le_mul_of_nonneg_left (sq_tail_le _ hS2 w hw) (by linarith)
      _ = 8 := by
          have hwne : w ≠ 0 := hw0.ne'
          field_simp
          ring
  have hbandw : ∀ i : Fin X.K, ∑ p ∈ P X i, (1 + φw p) / (p : ℝ) ≤ B := by
    intro i
    have hterm2 : ∀ p ∈ P X i, (1 + φw p) / (p : ℝ) ≤
        5 / 2 * (1 / (p : ℝ)) + 5 / 2 * w * (if w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
      intro p hp
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPp i p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hpne : (p : ℝ) ≠ 0 := hp0.ne'
      have h3 : 3 / (p : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
      have h4 : (1 + 3 / (p : ℝ)) * (1 / (p : ℝ)) ≤ 5 / 2 * (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      simp only [hφw, hu]
      split_ifs with hwp
      · have e : (1 + ((1 + 3 / (p : ℝ)) * (1 + w * (1 / (p : ℝ))) - 1)) / (p : ℝ) =
            (1 + 3 / (p : ℝ)) * (1 / (p : ℝ)) + (1 + 3 / (p : ℝ)) * w * (1 / (p : ℝ) ^ 2) := by
          field_simp
          ring
        rw [e]
        have h5 : (1 + 3 / (p : ℝ)) * w * (1 / (p : ℝ) ^ 2) ≤ 5 / 2 * w * (1 / (p : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hw0.le
        linarith
      · have e : (1 + ((1 + 3 / (p : ℝ)) * (1 + w * 0) - 1)) / (p : ℝ) =
            (1 + 3 / (p : ℝ)) * (1 / (p : ℝ)) := by
          field_simp
          ring
        rw [e]
        simp only [mul_zero, add_zero]
        exact h4
    calc ∑ p ∈ P X i, (1 + φw p) / (p : ℝ)
        ≤ ∑ p ∈ P X i, (5 / 2 * (1 / (p : ℝ)) +
            5 / 2 * w * (if w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)) :=
          Finset.sum_le_sum hterm2
      _ = 5 / 2 * ∑ p ∈ P X i, (1 : ℝ) / (p : ℝ) +
            5 / 2 * w * ∑ p ∈ (P X i).filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_filter (fun p : ℕ => w < (p : ℝ))]
      _ ≤ 5 / 2 * |v1| + 5 / 2 * w * (2 / w) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (hVb i) (le_abs_self v1))
            (by norm_num)) ?_
          exact mul_le_mul_of_nonneg_left (sq_tail_le (P X i) (hPp i) w hw) (by linarith)
      _ = B := by
          have hwne : w ≠ 0 := hw0.ne'
          rw [hB]
          field_simp
  -- products over the bands
  have hprod : ∀ φ : ℕ → ℝ, (∀ p, 0 ≤ φ p) → (∀ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) ≤ B) →
      ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) ≤ B ^ K0 := by
    intro φ hφ hb
    calc ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) ≤ ∏ _i : Fin X.K, B :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun p hp => by
            have := hφ p; positivity)) (fun i _ => hb i)
      _ = B ^ K0 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hXK]
  have hB1 := hprod φg hφg0 hbandg
  have hB2 := hprod φw hφw0 hbandw
  have hBK : 0 ≤ B ^ K0 := pow_nonneg hB0 K0
  constructor
  · calc ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)))
        = ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * G φg N := rfl
      _ ≤ Y * Real.exp 3 * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φg p) / (p : ℝ) :=
          moment_le X ξ γ hξ hγ φg hφg0 _ hMg Y hY0
      _ ≤ Y * Real.exp 3 * B ^ K0 :=
          mul_le_mul_of_nonneg_left hB1 (mul_nonneg hY0 (Real.exp_pos 3).le)
      _ = (B ^ K0 * Y) * Real.exp 3 := by ring
      _ ≤ (B ^ K0 * Y) * Real.exp 8 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (mul_nonneg hBK hY0)
      _ = Real.exp 8 * B ^ K0 * Y := by ring
  · have hpt : ∀ N : ℕ, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
        (∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) ≤
        (1 / w) * (‖TypeI.Fb X (sig ξ) γ N‖ * G φw N) := by
      intro N
      have hT : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) =
          ∑ p ∈ N.primeFactors, u p := by
        simp only [hu, Finset.sum_filter]
      have hGw : G φw N = (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
          ∏ p ∈ N.primeFactors, (1 + w * u p) := by
        unfold G
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        simp only [hφw]
        ring
      have hpr := one_add_sum_le_prod (fun p => w * u p) N.primeFactors
        (fun p _ => mul_nonneg hw0.le (hu0 p))
      have hg1 : 0 ≤ ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)) :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have key : w * ∑ p ∈ N.primeFactors, u p ≤ ∏ p ∈ N.primeFactors, (1 + w * u p) := by
        rw [Finset.mul_sum]
        linarith
      have hF := norm_nonneg (TypeI.Fb X (sig ξ) γ N)
      rw [hT, hGw]
      have e : (1 / w) * (‖TypeI.Fb X (sig ξ) γ N‖ * ((∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
          ∏ p ∈ N.primeFactors, (1 + w * u p))) =
          ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
            ((∏ p ∈ N.primeFactors, (1 + w * u p)) / w) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hF hg1)
      rw [le_div_iff₀ hw0]
      linarith [key, mul_comm (∑ p ∈ N.primeFactors, u p) w]
    calc ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
          (∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ))
        ≤ ∑ N ∈ Icc 1 ⌊Y⌋₊, (1 / w) * (‖TypeI.Fb X (sig ξ) γ N‖ * G φw N) :=
          Finset.sum_le_sum (fun N _ => hpt N)
      _ = (1 / w) * ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * G φw N := by rw [Finset.mul_sum]
      _ ≤ (1 / w) * (Y * Real.exp 8 * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φw p) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (moment_le X ξ γ hξ hγ φw hφw0 _ hMw Y hY0)
            (one_div_pos.mpr hw0).le
      _ ≤ (1 / w) * (Y * Real.exp 8 * B ^ K0) := by
          refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hw0).le
          exact mul_le_mul_of_nonneg_left hB2 (mul_nonneg hY0 (Real.exp_pos 8).le)
      _ = Real.exp 8 * B ^ K0 * Y / w := by ring

end Fb1109
