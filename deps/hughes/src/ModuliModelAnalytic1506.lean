import ModuliPlanPatch
import ModuliAuxDimension
import ModuliAuxScale

namespace ModuliModelAnalytic1506
open Finset Filter ModuliPlan
open scoped Topology

lemma Lw_one_pos (W : ℝ) : 0 < Moduli.Lw W 1 := by
  simp only [Moduli.Lw, Nat.primeFactors_one, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, forall_const, ite_true, mul_one]
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  exact div_pos (by linarith) (by linarith)

lemma log_Lw_one (W : ℝ) :
    Real.log (Moduli.Lw W 1) =
      ∑ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, Real.log ((p : ℝ) / (p-1)) := by
  simp only [Moduli.Lw, Nat.primeFactors_one, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, forall_const, ite_true, mul_one]
  apply Real.log_prod
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  exact ne_of_gt (div_pos (by linarith) (by linarith))

lemma log_factor_bound {p : ℕ} (hp : 3 ≤ p) :
    Real.log ((p : ℝ)/(p-1)) ≤ (1 : ℝ)/p + (1/(p-2)-1/p) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (p : ℝ)) (by linarith : 0 < (p : ℝ)-1))
  have he : (p : ℝ)/(p-1)-1 = 1/(p-1) := by field_simp [ne_of_gt (by linarith : 0 < (p : ℝ)-1)]; ring
  rw [he] at h
  have hh : (1 : ℝ)/(p-1) ≤ 1/(p-2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

lemma cW_upper (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w →
      |Moduli.Vsum c w - Real.log c| ≤ C/w)
    {W : ℝ} (hW : 2 ≤ W) :
    Moduli.Lw W 1 ≤ Real.exp (C / Real.log 2 + 3) / Real.log 2 * Real.log (W+1) := by
  classical
  let s := (Icc 1 ⌊W⌋₊).filter Nat.Prime
  let t := s.erase 2
  have h2 : 2 ∈ s := by
    simp only [s, mem_filter, mem_Icc]
    exact ⟨⟨by norm_num, (Nat.le_floor_iff (by linarith : 0 ≤ W)).mpr hW⟩, Nat.prime_two⟩
  have ht : ∀ q ∈ t, 3 ≤ q := by
    intro q hq
    obtain ⟨hne, hqs⟩ := Finset.mem_erase.mp hq
    have hp := (Finset.mem_filter.mp hqs).2.two_le
    omega
  have hsub : t ⊆ ModuliAux.oddInterval 2 (W+1) := by
    intro q hq
    have hqs := (Finset.mem_erase.mp hq).2
    have hp := Finset.mem_filter.mp hqs
    have hqW : (q : ℝ) ≤ W := (Nat.le_floor_iff (by linarith : 0 ≤ W)).mp (Finset.mem_Icc.mp hp.1).2
    exact (ModuliAux.mem_oddInterval_iff 2 (W+1) q).mpr
      ⟨hp.2, ht q hq, by exact_mod_cast hp.2.two_le, by linarith⟩
  have hrec : (∑ q ∈ t, (1 : ℝ)/q) ≤
      Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 1/3 := by
    apply le_trans _ (ModuliAux.interval_reciprocal_sum_le C hC hb (by norm_num) (by linarith : (2 : ℝ) < W+1))
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q _ _
    positivity
  have hcorr := ModuliAux.correction_sum_le_three_halves t ht
  have htlog : (∑ q ∈ t, Real.log ((q : ℝ)/(q-1))) ≤
      (∑ q ∈ t, (1 : ℝ)/q) + 3/2 := by
    calc
      _ ≤ ∑ q ∈ t, ((1 : ℝ)/q + (1/(q-2)-1/q)) :=
        Finset.sum_le_sum fun q hq => log_factor_bound (ht q hq)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (Moduli.Lw W 1) ≤
      Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3 := by
    rw [log_Lw_one]
    have hs := Finset.sum_erase_add s (fun q : ℕ => Real.log ((q : ℝ)/(q-1))) h2
    change (∑ q ∈ t, Real.log ((q : ℝ)/(q-1))) + Real.log ((2 : ℝ)/(2-1)) = _ at hs
    norm_num at hs
    change (∑ q ∈ s, Real.log ((q : ℝ)/(q-1))) ≤ _
    linarith
  have hlogp : 0 < Real.log (W+1)/Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) ModuliAux.log_two_pos
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (Lw_one_pos W)] at he
  calc
    _ ≤ Real.exp (Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3) := he
    _ = _ := by
      rw [show Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3 =
        Real.log (Real.log (W+1)/Real.log 2) + (C/Real.log 2 + 3) by ring]
      rw [Real.exp_add, Real.exp_log hlogp]
      ring

end ModuliModelAnalytic1506

namespace ModuliModelAnalytic1506
open Finset Filter ModuliPlan
open scoped Topology

lemma w_base_le (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) (i : Fin (N+1)) :
    Real.log x ^ k κ ≤ w N κ x i := by
  have hl := Real.rpow_nonneg (Real.log_nonneg hx) (k κ)
  have hp : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
  dsimp [w]
  nlinarith

lemma wLast_tendsto (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (wLast N κ) atTop atTop := by
  have hb := (tendsto_rpow_atTop (ModuliAuxScale.k_pos hκ)).comp Real.tendsto_log_atTop
  exact hb.atTop_mul_const (by positivity : (0 : ℝ) < 16^N)

lemma eventually_bands_lower (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (hB : Moduli.BandEst) :
    ∀ᶠ x : ℝ in atTop, ∀ i : Fin (N+1), (1/2 : ℝ) ≤ Moduli.Vsum 2 (w N κ x i) := by
  obtain ⟨C, hC, hb⟩ := hB
  have hd : 0 < Real.log 2 - (1/2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hbase := (tendsto_rpow_atTop (ModuliAuxScale.k_pos hκ)).comp Real.tendsto_log_atTop
  filter_upwards [hbase.eventually (eventually_ge_atTop (max (Real.log 2) (C/(Real.log 2-1/2)))),
    eventually_ge_atTop (1 : ℝ)] with x ht hx i
  have hwb := w_base_le N κ hx i
  have hw : Real.log 2 ≤ w N κ x i := (le_max_left _ _).trans (ht.trans hwb)
  have hwd : C/(Real.log 2-1/2) ≤ w N κ x i := (le_max_right _ _).trans (ht.trans hwb)
  have hmul : C ≤ (Real.log 2-1/2) * w N κ x i := by
    have hh := (div_le_iff₀ hd).mp hwd
    nlinarith
  have hwpos : 0 < w N κ x i := ModuliAux.log_two_pos.trans_le hw
  have hdiv : C / w N κ x i ≤ Real.log 2-1/2 := (div_le_iff₀ hwpos).mpr hmul
  have hh := (abs_le.mp (hb 2 (by norm_num) _ hw)).1
  linarith

lemma eventually_logW (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ W B x ∧ Real.log (W B x+1) ≤ Real.log x := by
  have hM : 1 ≤ max B 1 := le_max_right B 1
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (2*Real.log 2))),
    Real.tendsto_log_atTop.eventually (ModuliAuxScale.eventually_mul_log_le_rpow (by norm_num : (0 : ℝ)<1) (2*max B 1))]
    with x hL hlog
  have hL2 : 2 ≤ Real.log x := (le_max_left _ _).trans hL
  have hLL : 2*Real.log 2 ≤ Real.log x := (le_max_right _ _).trans hL
  have hW : 2 ≤ W B x := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) hM
    simpa [W] using le_trans hL2 (by simpa using hh)
  have hWpos : 0 < W B x := by linarith
  have hupper : W B x+1 ≤ 2*W B x := by linarith
  have hh := Real.log_le_log (by linarith : 0 < W B x+1) hupper
  rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) (ne_of_gt hWpos)] at hh
  have hlogW : Real.log (W B x) = max B 1 * Real.log (Real.log x) := by
    unfold W
    exact Real.log_rpow (by linarith : 0 < Real.log x) _
  rw [hlogW] at hh
  simp only [Real.rpow_one] at hlog
  exact ⟨hW, by linarith⟩

lemma eventually_cW_small (B : ℝ) (hB : Moduli.BandEst) {E δ : ℝ}
    (hE : 0 ≤ E) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, E*cW B x*Real.log x^(-2 : ℝ) ≤ δ := by
  obtain ⟨C, hC, hb⟩ := hB
  let K := Real.exp (C/Real.log 2+3)/Real.log 2
  have hK : 0 < K := div_pos (Real.exp_pos _) ModuliAux.log_two_pos
  filter_upwards [eventually_logW B,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (E*K/δ)))] with x hx hL
  have hL1 : 1 ≤ Real.log x := (le_max_left _ _).trans hL
  have hLδ : E*K/δ ≤ Real.log x := (le_max_right _ _).trans hL
  have hLp : 0 < Real.log x := by linarith
  have hc : cW B x ≤ K*Real.log x :=
    (cW_upper C hC hb hx.1).trans (mul_le_mul_of_nonneg_left hx.2 hK.le)
  have hpower : Real.log x^(-2 : ℝ) = ((Real.log x)^2)⁻¹ := by
    rw [Real.rpow_neg hLp.le, Real.rpow_two]
  have hmain := mul_le_mul_of_nonneg_left hc hE
  have hsmall : E*K ≤ δ*Real.log x := by
    have := (div_le_iff₀ hδ).mp hLδ
    nlinarith
  rw [hpower]
  rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hLp)]
  nlinarith

end ModuliModelAnalytic1506

namespace ModuliModelAnalytic1506
open Filter ModuliPlan
open scoped Topology

lemma eventually_slice_size (N : ℕ) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (y0 : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 < wLast N κ x ∧
      ∀ y : ℝ, Real.exp (wLast N κ x) ≤ y →
        y0 ≤ y ∧ wLast N κ x ≤ c*y/4 := by
  filter_upwards [(wLast_tendsto N hκ).eventually
    (eventually_ge_atTop (max 1 (max (8/c) (Real.log (max 2 y0)))))] with x hx
  have hw1 : 1 ≤ wLast N κ x := (le_max_left _ _).trans hx
  have hwc : 8/c ≤ wLast N κ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hwy : Real.log (max 2 y0) ≤ wLast N κ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  refine ⟨by linarith, fun y hy => ⟨?_, ?_⟩⟩
  · have he := Real.exp_le_exp.mpr hwy
    rw [Real.exp_log (by positivity : (0 : ℝ) < max 2 y0)] at he
    exact (le_max_right _ _).trans (he.trans hy)
  · have hwpos : 0 ≤ wLast N κ x := by linarith
    have hquad := Real.quadratic_le_exp_of_nonneg hwpos
    have hmul := (div_le_iff₀ hc).mp hwc
    have hquadC := mul_le_mul_of_nonneg_left (hquad.trans hy) hc.le
    nlinarith [sq_nonneg (wLast N κ x), mul_nonneg hwpos (by nlinarith : 0 ≤ c*wLast N κ x-8)]

end ModuliModelAnalytic1506
