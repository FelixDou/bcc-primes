import BCCAtCofactor
import BCCPairs

/-!
# A quantitative strengthening

Use the three estimates in the OMA reduction to retain a positive main term
on every sufficiently large dyadic interval. Each counted shift is squarefree
with the same number of prime factors, all congruent to 3 modulo 4.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace BCC.Counting

open Finset Filter ModuliPlan Moduli2Plan Moduli2LargeCount1527
open OMA.R_arxiv_2401_00270_R2
open scoped Classical

noncomputable def cofactors (x : ℝ) (a : ℕ) : Finset ℕ :=
  (Icc 1 (⌊2*x⌋₊+2)).filter fun h =>
    h.Prime ∧ h%4 = 3 ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x

noncomputable def weighted (N : ℕ) (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ u : Tuples N 1 x, if ∀ i, (u i).val%4 = 3 then
    ∑ h ∈ cofactors x (tupleProd u), f (shift (tupleProd u) h).toNat else 0

lemma sub (N : ℕ) (x : ℝ) (f g : ℕ → ℝ) :
    weighted N x (fun n => f n - g n) = weighted N x f - weighted N x g := by
  unfold weighted
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp only [sum_sub_distrib,sub_zero]

lemma magnitude {x : ℝ} (hx : 2 ≤ x) (n : ℤ) (hlo : x < (n:ℝ)) (hhi : (n:ℝ) ≤ 2*x) :
    Real.log (n.toNat:ℝ) ≤ 2 * Real.log x := by
  have hn : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < (n:ℝ))
  have e : (n.toNat:ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hx' : 0 < x := by linarith
  rw [e,two_mul,← Real.log_mul hx'.ne' hx'.ne']
  exact Real.log_le_log (by linarith) (hhi.trans (mul_le_mul_of_nonneg_right hx hx'.le))

lemma count_weight {x : ℝ} (hx : 2 ≤ x) (N : ℕ) :
    weighted N x Cofactor.primeLog ≤ (selected N x).card * (2 * Real.log x) := by
  calc
    _ ≤ ∑ _z ∈ selected N x, 2 * Real.log x := by
      unfold weighted selected pairSet
      rw [sum_filter,sum_filter,sum_product]
      apply sum_le_sum
      intro u _
      rw [show (if ∀ i, (u i).val%4 = 3 then
            ∑ h ∈ cofactors x (tupleProd u), Cofactor.primeLog (shift (tupleProd u) h).toNat
            else 0) =
          ∑ h ∈ cofactors x (tupleProd u), (if ∀ i, (u i).val%4 = 3 then
            Cofactor.primeLog (shift (tupleProd u) h).toNat else 0) from by
            by_cases hu : ∀ i, (u i).val%4 = 3 <;> simp [hu]]
      unfold cofactors
      rw [sum_filter]
      apply sum_le_sum
      intro h _
      dsimp only
      have hL := Real.log_nonneg (by linarith : 1 ≤ x)
      unfold Cofactor.primeLog
      split_ifs with h1 h2 h3 h4 h5 <;> first
        | exact magnitude hx _ h1.2.2.1 h1.2.2.2
        | linarith
        | grind
    _ = _ := by rw [sum_const,nsmul_eq_mul]


lemma main_term {N : ℕ} {m c x : ℝ} (hm : 0 < m) (hc : 0 < c) (hx : 1 < x)
    (M : ℕ → ℝ)
    (ht : ∀ i, c ≤ ∑ q ∈ Moduli.band 2 (w N 1 x i), if q % 4 = 3 then (1:ℝ) / q else 0)
    (hmodel : ∀ u : Tuples N 1 x, m * x / ((tupleProd u : ℝ) * Real.log x) ≤
      ∑ h ∈ cofactors x (tupleProd u), M (shift (tupleProd u) h).toNat) :
    (m * c^(N+1)) * x / Real.log x ≤ weighted N x M := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  let P (i) := Moduli.band 2 (w N 1 x i)
  have hprod : c ^ (N+1) ≤
      ∏ i, ∑ q ∈ P i, if q % 4 = 3 then (1:ℝ) / q else 0 := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := (univ : Finset (Fin (N+1)))) (fun _ _ => hc.le)
        (fun i _ => ht i))
  rw [← tuple_mass] at hprod
  rw [show m*c^(N+1)*x/Real.log x = m*x/Real.log x*c^(N+1) by ring]
  apply (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ m*x/Real.log x)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  split_ifs
  · rw [div_mul_div_comm, mul_one, mul_comm (Real.log x)]
    exact hmodel u
  · rw [mul_zero]

theorem quantitative (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop,
      d * x / (Real.log x)^2 ≤ ((family k x).card : ℝ) := by
  obtain ⟨N,B,C,hcmp⟩ := h1
  obtain ⟨m,hm,hmodel⟩ := h2 N B
  obtain ⟨c,hc,hband⟩ := h3
  have hev : ∀ᶠ x : ℝ in atTop, ∀ i, c ≤ ∑ q ∈ Moduli.band 2 (w N 1 x i),
      if q % 4 = 3 then (1:ℝ)/q else 0 := by
    apply eventually_all.mpr
    intro i
    have hw : Tendsto (fun x => w N 1 x i) atTop atTop :=
      ((tendsto_rpow_atTop (ModuliAuxScale.k_pos (by norm_num : (0:ℝ) < 1))).comp
       Real.tendsto_log_atTop).atTop_mul_const (by positivity : (0:ℝ) < 16 ^ i.val)
    exact hw.eventually hband
  let a := m * c^(N+1)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨N+2,by omega,a/4,by positivity,?_⟩
  filter_upwards [hcmp,hmodel,hev,eventually_scale N (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2*(C+1)/a)]
    with x he hlower ht hparams hx hbig
  obtain ⟨hx1,hL1,_,hL4⟩ := hparams
  let M := Moduli.Lw (W B x)
  have hv : a*x/Real.log x ≤ weighted N x M := by
    apply main_term hm hc (by linarith) M ht
    rw [← Cofactor.k_one] at hlower
    exact hlower
  have hw : weighted N x M - weighted N x Cofactor.primeLog ≤ C*x / Real.log x^2 := by
    rw [← sub]
    rw [← Cofactor.k_one] at he
    exact he (fun q => q % 4 = 3) (fun q => q % 4 = 3)
  have hr : 0 < Real.log x := by linarith
  have hC : 2*(C+1) ≤ a * Real.log x := by
    rw [mul_comm a]; exact (div_le_iff₀ ha).mp hbig
  apply (Moduli2PrimePairs1524.absorb a C x (Real.log x) (2*Real.log x) 0 ha
    (by linarith) hr (by positivity) le_rfl hC (by positivity)).trans
  refine le_trans ?_ (Nat.cast_le.mpr (distinct hx1 hL4))
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.log x)]
  linarith only [hv, hw, count_weight hx N]

theorem of_comparison (hh : ThmCof.Std2Body) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop,
      d * x / (Real.log x)^2 ≤ ((family k x).card : ℝ) :=
  quantitative (Cofactor.h1 hh) Progressions.h2 Band.h3

end BCC.Counting

#print axioms BCC.Counting.of_comparison
