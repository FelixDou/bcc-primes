import MsInvLParts

/-!
# unit: `ArcsMSInvL.UpperL` (node n73, the paper line 859, "In this region L(w,χ) ≪ 𝓛^2")

`LRight → UpperL`, where `LRight` is the frozen statement of node n25 (closed), used through `--uses n25`.

For `X ≥ 8`, `q ≥ 1`, `χ` mod `q`, `s = σ + it` with `σ ≥ 1 - δ` (`δ = dlt q X`), `10 ≤ |t| ≤ 3X`, and
`T = log 3X`, `H = Hq q X = log(q+2) + T`:

* `σ ≥ 1`: `LRight` gives `‖L‖ ≤ 5 log(q(|t|+2)) ≤ 5 log(q+2) + 10 T ≤ 400 H` (`|t| + 2 ≤ (3X)^2`).
* `σ ≤ 1`: Mathlib's `L(s, χ) = q^{-s} ∑_{j : ZMod q} χ(j) ζ(s, toAddCircle j)`, and
 `toAddCircle j` is the class of `u_j`, with `u_j = j.val/q` for `j.val ≠ 0` and `u_j = 1` for `j.val = 0`,
 so `0 < u_j ≤ 1` and `q u_j = n_j ∈ {1, …, q}`, `j ↦ n_j` injective. Write `ζ(s,u_j) = u_j^{-s} + R_j`.
 `FordHurwitz` (conjugated for `t < 0`: probe n39, here under this namespace) bounds `‖R_j‖` by
 `76.2 |t|^{4.45 (1-σ)^{3/2}} (log|t|)^{2/3} ≤ 76.2 · 2 · T`, because
 `4.45 (1-σ)^{3/2} log|t| ≤ 4.45 δ^{3/2} T = 4.45 (δ T^{2/3})^{3/2} ≤ 4.45 · 2/123 < log 2`
 (`δ T^{2/3} ≤ 2/123` from `δ^{-1} ≥ 61.5 T^{2/3} (log T)^{1/3}` and `log T ≥ 1`).
 Then `‖L‖ ≤ ∑_j n_j^{-σ} + q^{1-σ} · 152.4 T`, with `q^{1-σ} ≤ q^δ ≤ 2` (`δ log q ≤ 1/10.5 < log 2`) and
 `n_j^{-σ} = n_j^{1-σ}/n_j ≤ 2/n_j`, so `∑_j n_j^{-σ} ≤ 2 ∑_{n ≤ q} 1/n ≤ 2(1 + log q)`.
 Total `≤ 2 + 2 log q + 304.8 T ≤ 400 H` since `T ≥ 3`.
-/

open Complex
open scoped ComplexConjugate

namespace UpperL739

open ArcsMS ArcsMSCore

/-! ## Conjugation for Hurwitz zeta (probe n39, `Conj716`, re-proved here under a fresh namespace) -/

/-- `ζ(conj s, a) = conj ζ(s, a)` for real `a ∈ [0, 1]` and `s ≠ 1`. -/
theorem hurwitzZeta_conj {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (conj s) =
      conj (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s) := by
  have hf_an : AnalyticOnNhd ℂ (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (HurwitzZeta.differentiableAt_hurwitzZeta _ hz).differentiableWithinAt)
      isOpen_compl_singleton
  have hg_an : AnalyticOnNhd ℂ
      (fun z ↦ conj (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (conj z))) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_conj_conj_iff.mpr <|
        HurwitzZeta.differentiableAt_hurwitzZeta _ <|
          (map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hz).differentiableWithinAt)
      isOpen_compl_singleton
  have hgz (z : ℂ) (hz : 1 < z.re) :
      conj (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (conj z)) =
        HurwitzZeta.hurwitzZeta (a : UnitAddCircle) z := by
    rw [(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha (by rwa [conj_re])).tsum_eq.symm,
      conj_tsum, (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hz).tsum_eq.symm]
    refine tsum_congr fun n ↦ ?_
    have harg : ((n : ℂ) + (a : ℂ)).arg ≠ Real.pi := by
      rw [show ((n : ℂ) + (a : ℂ)) = (((n : ℝ) + a : ℝ) : ℂ) by push_cast; ring,
        Complex.arg_ofReal_of_nonneg (by have := ha.1; positivity)]
      exact Real.pi_pos.ne
    rw [map_div₀, map_one, ← conj_cpow _ _ harg, map_add, conj_natCast, conj_ofReal]
  have heq : Set.EqOn (fun z ↦ conj (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (conj z)))
      (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) {1}ᶜ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by simp : (2 : ℂ) ∈ _)
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp)) hgz)
  simpa using congrArg (starRingEnd ℂ) (heq hs)

/-- `FordHurwitz` at negative heights: the same bound with `|t| = -t` for `t ≤ -3`. -/
theorem fordNeg (hF : FordHurwitz) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (σ t : ℝ)
    (ht : t ≤ -3) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) :
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      76.2 * (-t) ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log (-t) ^ (2 / 3 : ℝ) := by
  have h := hF u hu0 hu1 σ (-t) (by linarith) hσ1 hσ2
  set w : ℂ := (σ : ℂ) + ((-t : ℝ) : ℂ) * I with hw
  have hconj : (σ : ℂ) + (t : ℂ) * I = conj w := by
    apply Complex.ext <;> simp [hw]
  have hs1 : w ≠ 1 := by
    intro e
    have := congrArg Complex.im e
    simp [hw] at this
    linarith
  have huarg : (u : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hu0.le]
    exact Real.pi_pos.ne
  have hpow : (u : ℂ) ^ (-(conj w)) = conj ((u : ℂ) ^ (-w)) := by
    have := conj_cpow (u : ℂ) (-(conj w)) huarg
    rw [conj_ofReal] at this
    simp only [map_neg, Complex.conj_conj] at this
    exact this
  rw [hconj, hurwitzZeta_conj ⟨hu0.le, hu1⟩ hs1, hpow, ← map_sub, Complex.norm_conj]
  exact h

/-- `FordHurwitz` at `|t| ≥ 3`, both signs, literals as fractions (`76.2 = 381/5`, `4.45 = 89/20`). -/
theorem fordAbs (hF : FordHurwitz) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (σ t : ℝ)
    (ht : 3 ≤ |t|) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) :
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      381 / 5 * |t| ^ ((89 / 20 : ℝ) * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |t| ^ (2 / 3 : ℝ) := by
  have e1 : (76.2 : ℝ) = 381 / 5 := by norm_num
  have e2 : (4.45 : ℝ) = 89 / 20 := by norm_num
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    have h := hF u hu0 hu1 σ t ht hσ1 hσ2
    rw [e1, e2] at h
    exact h
  · rw [abs_of_neg h0] at ht ⊢
    have h := fordNeg hF u hu0 hu1 σ t (by linarith) hσ1 hσ2
    rw [e1, e2] at h
    exact h

/-! ## The parameters -/

/-- The denominator of `dlt`, literals as fractions. -/
noncomputable def DD (q : ℕ) (X : ℝ) : ℝ :=
  21 / 2 * Real.log ((q : ℝ) + 2) + 123 / 2 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
    Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)

lemma dlt_eq (q : ℕ) (X : ℝ) : dlt q X = 1 / DD q X := by
  unfold dlt DD
  rw [show (10.5 : ℝ) = 21 / 2 by norm_num, show (61.5 : ℝ) = 123 / 2 by norm_num]

lemma exp_three_lt : Real.exp 3 < 24 := by
  have h1 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
    _ < 24 := by norm_num

lemma T_ge {X : ℝ} (hX : 8 ≤ X) : 3 ≤ Real.log (3 * X) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := exp_three_lt
  linarith

lemma logT_ge {X : ℝ} (hX : 8 ≤ X) : 1 ≤ Real.log (Real.log (3 * X)) := by
  have hT := T_ge hX
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

lemma DD_ge_T (q : ℕ) {X : ℝ} (hX : 8 ≤ X) :
    123 / 2 * Real.log (3 * X) ^ (2 / 3 : ℝ) ≤ DD q X := by
  have hT := T_ge hX
  have hlT := logT_ge hX
  have h1 : 1 ≤ Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := Real.one_le_rpow hlT (by norm_num)
  have h2 : 0 ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h3 : 0 ≤ Real.log ((q : ℝ) + 2) :=
    Real.log_nonneg (by have := q.cast_nonneg (α := ℝ); linarith)
  unfold DD
  nlinarith

lemma DD_ge_q (q : ℕ) {X : ℝ} (hX : 8 ≤ X) : 21 / 2 * Real.log ((q : ℝ) + 2) ≤ DD q X := by
  have hT := T_ge hX
  have hlT := logT_ge hX
  have h1 : 0 ≤ Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ 123 / 2 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
      Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := by positivity
  unfold DD
  linarith

lemma DD_pos (q : ℕ) {X : ℝ} (hX : 8 ≤ X) : 0 < DD q X := by
  have h := DD_ge_T q hX
  have hT := T_ge hX
  have h1 : 1 ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

lemma dlt_pos (q : ℕ) {X : ℝ} (hX : 8 ≤ X) : 0 < dlt q X := by
  rw [dlt_eq]
  exact one_div_pos.mpr (DD_pos q hX)

lemma dlt_le (q : ℕ) {X : ℝ} (hX : 8 ≤ X) : dlt q X ≤ 2 / 123 := by
  have h := DD_ge_T q hX
  have hT := T_ge hX
  have h1 : 1 ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hD := DD_pos q hX
  rw [dlt_eq, div_le_div_iff₀ hD (by norm_num)]
  linarith

/-- `q^e ≤ 2` for `e ≤ δ` (`δ log q ≤ 2/21 < log 2`). -/
lemma qpow_le (q : ℕ) (hq : 1 ≤ q) {X : ℝ} (hX : 8 ≤ X) {e : ℝ} (he : e ≤ dlt q X) :
    (q : ℝ) ^ e ≤ 2 := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD := DD_pos q hX
  have hDq := DD_ge_q q hX
  have h1 : (q : ℝ) ^ e ≤ (q : ℝ) ^ (dlt q X) := Real.rpow_le_rpow_of_exponent_le hqr he
  have h2 : (q : ℝ) ^ (dlt q X) = Real.exp (Real.log q * dlt q X) :=
    Real.rpow_def_of_pos (by linarith) _
  have hlq : Real.log q ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log q * dlt q X ≤ 2 / 21 := by
    rw [dlt_eq, mul_one_div, div_le_iff₀ hD]
    linarith
  have h4 : Real.exp (Real.log q * dlt q X) ≤ 2 := by
    have hl2 := Real.log_two_gt_d9
    norm_num at hl2
    calc Real.exp (Real.log q * dlt q X) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  linarith

/-- The exponent of Ford's bound: `y^{4.45 e^{3/2}} ≤ 2` for `0 ≤ e ≤ δ`, `1 ≤ y ≤ 3X`. -/
lemma fordexp_le (q : ℕ) {X : ℝ} (hX : 8 ≤ X) {e y : ℝ} (he0 : 0 ≤ e) (he : e ≤ dlt q X)
    (hy1 : 1 ≤ y) (hy : y ≤ 3 * X) : y ^ ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ)) ≤ 2 := by
  have hT := T_ge hX
  have hD := DD_pos q hX
  have hDT := DD_ge_T q hX
  have hδpos := dlt_pos q hX
  have hT23pos : 0 < Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have ha : dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ) ≤ 2 / 123 := by
    rw [dlt_eq, one_div_mul_eq_div, div_le_div_iff₀ hD (by norm_num)]
    linarith
  have ha0 : 0 < dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ) := mul_pos hδpos hT23pos
  have hid : dlt q X ^ (3 / 2 : ℝ) * Real.log (3 * X) =
      (dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow hδpos.le hT23pos.le, ← Real.rpow_mul (by linarith)]
    norm_num
  have hpow : (dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
      dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ) := by
    calc (dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
        ≤ (dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ha0 (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  have he32 : e ^ (3 / 2 : ℝ) ≤ dlt q X ^ (3 / 2 : ℝ) := Real.rpow_le_rpow he0 he (by norm_num)
  have he32nn : 0 ≤ e ^ (3 / 2 : ℝ) := Real.rpow_nonneg he0 _
  have hly : Real.log y ≤ Real.log (3 * X) := Real.log_le_log (by linarith) hy
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have h1 : Real.log y * e ^ (3 / 2 : ℝ) ≤ Real.log (3 * X) * dlt q X ^ (3 / 2 : ℝ) :=
    mul_le_mul hly he32 he32nn (by linarith)
  have h2 : Real.log (3 * X) * dlt q X ^ (3 / 2 : ℝ) ≤ 2 / 123 := by
    rw [mul_comm, hid]
    linarith
  have hexp : Real.log y * ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ)) ≤ Real.log 2 := by
    have hl2 := Real.log_two_gt_d9
    norm_num at hl2
    have e3 : Real.log y * ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ)) =
        89 / 20 * (Real.log y * e ^ (3 / 2 : ℝ)) := by ring
    rw [e3]
    linarith
  calc y ^ ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ))
      = Real.exp (Real.log y * ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ))) :=
        Real.rpow_def_of_pos (by linarith) _
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hexp
    _ = 2 := Real.exp_log (by norm_num)

/-- `(log y)^{2/3} ≤ log 3X` for `1 ≤ y ≤ 3X`. -/
lemma logpow_le {X : ℝ} (hX : 8 ≤ X) {y : ℝ} (hy1 : 1 ≤ y) (hy : y ≤ 3 * X) :
    Real.log y ^ (2 / 3 : ℝ) ≤ Real.log (3 * X) := by
  have hT := T_ge hX
  have hly : Real.log y ≤ Real.log (3 * X) := Real.log_le_log (by linarith) hy
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  calc Real.log y ^ (2 / 3 : ℝ) ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hly0 hly (by norm_num)
    _ ≤ Real.log (3 * X) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = Real.log (3 * X) := Real.rpow_one _

/-- The Hurwitz remainder in the region: `‖ζ(s,u) - u^{-s}‖ ≤ 152.4 log 3X`. -/
lemma remainder_le (hF : FordHurwitz) (q : ℕ) {X : ℝ} (hX : 8 ≤ X) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) {σ t : ℝ} (hσ : 1 - dlt q X ≤ σ) (hσ1 : σ ≤ 1) (ht : 10 ≤ |t|)
    (ht' : |t| ≤ 3 * X) :
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ 1524 / 10 * Real.log (3 * X) := by
  have hδ := dlt_le q hX
  have hσh : 1 / 2 ≤ σ := by linarith
  have h := fordAbs hF u hu0 hu1 σ t (by linarith) hσh hσ1
  have hE := fordexp_le q hX (e := 1 - σ) (y := |t|) (by linarith) (by linarith) (by linarith) ht'
  have hL := logpow_le hX (y := |t|) (by linarith) ht'
  have hL0 : 0 ≤ Real.log |t| ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hm := mul_le_mul hE hL hL0 (by norm_num : (0 : ℝ) ≤ 2)
  calc _ ≤ 381 / 5 * |t| ^ ((89 / 20 : ℝ) * (1 - σ) ^ (3 / 2 : ℝ)) *
        Real.log |t| ^ (2 / 3 : ℝ) := h
    _ = 381 / 5 * (|t| ^ ((89 / 20 : ℝ) * (1 - σ) ^ (3 / 2 : ℝ)) *
        Real.log |t| ^ (2 / 3 : ℝ)) := by ring
    _ ≤ 381 / 5 * (2 * Real.log (3 * X)) := by linarith
    _ = 1524 / 10 * Real.log (3 * X) := by ring

/-! ## The Hurwitz parameters `u_j` and the integers `n_j = q u_j` -/

/-- `u_j = j.val / q`, with `u_0 = 1` (the class of `0` in `ℝ/ℤ` is the class of `1`). -/
noncomputable def uu {q : ℕ} (j : ZMod q) : ℝ := if j.val = 0 then 1 else (j.val : ℝ) / q

/-- `n_j = q u_j ∈ {1, …, q}`. -/
def nn {q : ℕ} (j : ZMod q) : ℕ := if j.val = 0 then q else j.val

lemma uu_pos {q : ℕ} [NeZero q] (j : ZMod q) : 0 < uu j := by
  unfold uu
  split_ifs with h
  · exact one_pos
  · have hj : 0 < j.val := Nat.pos_of_ne_zero h
    have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    exact div_pos (Nat.cast_pos.mpr hj) hq

lemma uu_le_one {q : ℕ} [NeZero q] (j : ZMod q) : uu j ≤ 1 := by
  unfold uu
  split_ifs with h
  · exact le_rfl
  · have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_one₀ hq]
    exact_mod_cast (ZMod.val_lt j).le

lemma toAddCircle_eq {q : ℕ} [NeZero q] (j : ZMod q) :
    ZMod.toAddCircle j = ((uu j : ℝ) : UnitAddCircle) := by
  rw [ZMod.toAddCircle_apply]
  unfold uu
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_div, AddCircle.coe_zero, AddCircle.coe_period]
  · rfl

lemma q_mul_uu {q : ℕ} [NeZero q] (j : ZMod q) : (q : ℝ) * uu j = (nn j : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold uu nn
  split_ifs with h
  · ring
  · field_simp

lemma nn_ge_one {q : ℕ} [NeZero q] (j : ZMod q) : 1 ≤ nn j := by
  unfold nn
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  split_ifs with h <;> omega

lemma nn_le {q : ℕ} [NeZero q] (j : ZMod q) : nn j ≤ q := by
  unfold nn
  have := ZMod.val_lt j
  split_ifs <;> omega

lemma nn_inj {q : ℕ} [NeZero q] : Function.Injective (nn : ZMod q → ℕ) := by
  intro j k h
  have hj := ZMod.val_lt j
  have hk := ZMod.val_lt k
  apply ZMod.val_injective q
  unfold nn at h
  by_cases hj0 : j.val = 0
  · by_cases hk0 : k.val = 0
    · omega
    · rw [if_pos hj0, if_neg hk0] at h
      omega
  · by_cases hk0 : k.val = 0
    · rw [if_neg hj0, if_pos hk0] at h
      omega
    · rw [if_neg hj0, if_neg hk0] at h
      exact h

/-- `∑_j 1/n_j ≤ 1 + log q`. -/
lemma sum_inv_nn_le {q : ℕ} [NeZero q] :
    ∑ j : ZMod q, (1 / (nn j : ℝ)) ≤ 1 + Real.log q := by
  have himg := Finset.sum_image (s := Finset.univ) (g := (nn : ZMod q → ℕ))
    (f := fun n : ℕ => 1 / (n : ℝ)) (fun x _ y _ h => nn_inj h)
  rw [← himg]
  calc ∑ n ∈ Finset.univ.image (nn : ZMod q → ℕ), (1 / (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 q, (1 / (n : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_image] at hn
          obtain ⟨j, _, rfl⟩ := hn
          exact Finset.mem_Icc.mpr ⟨nn_ge_one j, nn_le j⟩
        · intro n _ _
          positivity
    _ = (harmonic q : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        simp only [one_div]
    _ ≤ 1 + Real.log q := harmonic_le_one_add_log q

/-! ## The two halves -/

/-- `σ ≤ 1`: `‖L(σ + it, χ)‖ ≤ 400 H` from `FordHurwitz`. -/
theorem left_bound (hF : FordHurwitz) {X : ℝ} (hX : 8 ≤ X) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hσ : 1 - dlt q X ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 10 ≤ |t|) (ht' : |t| ≤ 3 * X) :
    ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 400 * Hq q X := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := by linarith
  have hT := T_ge hX
  have hδpos := dlt_pos q hX
  -- one Hurwitz term
  have hterm : ∀ j : ZMod q,
      ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        uu j ^ (-σ) + 1524 / 10 * Real.log (3 * X) := by
    intro j
    rw [toAddCircle_eq j]
    have hR := remainder_le hF q hX (uu_pos j) (uu_le_one j) hσ hσ1 ht ht'
    have hpow : ‖((uu j : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ = uu j ^ (-σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (uu_pos j)]
      simp
    calc _ ≤ ‖((uu j : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ +
          ‖HurwitzZeta.hurwitzZeta ((uu j : ℝ) : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
            ((uu j : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ := norm_le_insert' _ _
      _ ≤ _ := by rw [hpow]; linarith
  -- Mathlib's definition of the L-function
  have hLdef : DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I) =
      (q : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        ∑ j : ZMod q, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)
          ((σ : ℂ) + (t : ℂ) * I) := rfl
  have hre : (-((σ : ℂ) + (t : ℂ) * I)).re = -σ := by simp
  rw [hLdef, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), hre]
  -- the sum
  have hsum : ‖∑ j : ZMod q, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)
        ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      ∑ j : ZMod q, (uu j ^ (-σ) + 1524 / 10 * Real.log (3 * X)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ j
    have h2 := hterm j
    have h3 := norm_nonneg
      (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) ((σ : ℂ) + (t : ℂ) * I))
    calc ‖χ j‖ * ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ 1 * ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) ((σ : ℂ) + (t : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := by rw [one_mul]; exact h2
  have hsplit : (q : ℝ) ^ (-σ) * ∑ j : ZMod q, (uu j ^ (-σ) + 1524 / 10 * Real.log (3 * X)) =
      ∑ j : ZMod q, (nn j : ℝ) ^ (-σ) + (q : ℝ) ^ (1 - σ) * (1524 / 10 * Real.log (3 * X)) := by
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.mul_rpow hqpos.le (uu_pos j).le, q_mul_uu j]
    · rw [show (1 - σ) = 1 + (-σ) by ring, Real.rpow_add hqpos, Real.rpow_one]
      ring
  -- the main terms
  have hA1 : ∀ j : ZMod q, (nn j : ℝ) ^ (-σ) ≤ 2 * (1 / (nn j : ℝ)) := by
    intro j
    have hn1 : (1 : ℝ) ≤ nn j := by exact_mod_cast nn_ge_one j
    have hnq : (nn j : ℝ) ≤ q := by exact_mod_cast nn_le j
    have hnpos : (0 : ℝ) < nn j := by linarith
    have e1 : (nn j : ℝ) ^ (-σ) = (nn j : ℝ) ^ (1 - σ) * (nn j : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have e2 : (nn j : ℝ) ^ (-1 : ℝ) = 1 / (nn j : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have h3 : (nn j : ℝ) ^ (1 - σ) ≤ (q : ℝ) ^ (1 - σ) :=
      Real.rpow_le_rpow hnpos.le hnq (by linarith)
    have h4 : (q : ℝ) ^ (1 - σ) ≤ 2 := qpow_le q hq1 hX (by linarith)
    have h5 : 0 < 1 / (nn j : ℝ) := by positivity
    rw [e1, e2]
    nlinarith
  have hA : ∑ j : ZMod q, (nn j : ℝ) ^ (-σ) ≤ 2 * (1 + Real.log q) := by
    calc ∑ j : ZMod q, (nn j : ℝ) ^ (-σ) ≤ ∑ j : ZMod q, 2 * (1 / (nn j : ℝ)) :=
          Finset.sum_le_sum fun j _ => hA1 j
      _ = 2 * ∑ j : ZMod q, (1 / (nn j : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 + Real.log q) := by linarith [sum_inv_nn_le (q := q)]
  have hB : (q : ℝ) ^ (1 - σ) ≤ 2 := qpow_le q hq1 hX (by linarith)
  have hlogq : Real.log q ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log hqpos (by linarith)
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hqr
  calc (q : ℝ) ^ (-σ) * ‖∑ j : ZMod q, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)
        ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (q : ℝ) ^ (-σ) * ∑ j : ZMod q, (uu j ^ (-σ) + 1524 / 10 * Real.log (3 * X)) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hqpos.le _)
    _ = ∑ j : ZMod q, (nn j : ℝ) ^ (-σ) + (q : ℝ) ^ (1 - σ) * (1524 / 10 * Real.log (3 * X)) :=
        hsplit
    _ ≤ 2 * (1 + Real.log q) + 2 * (1524 / 10 * Real.log (3 * X)) := by
        apply add_le_add hA
        exact mul_le_mul_of_nonneg_right hB (by linarith)
    _ ≤ 400 * Hq q X := by
        unfold Hq
        linarith

/-- `σ ≥ 1`: `‖L(σ + it, χ)‖ ≤ 400 H` from `LRight` (n25). -/
theorem right_bound (hLR : ArcsMSPlan.LRight) {X : ℝ} (hX : 8 ≤ X) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hσ1 : 1 ≤ σ) (ht : 10 ≤ |t|) (ht' : |t| ≤ 3 * X) :
    ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 400 * Hq q X := by
  have h := hLR q χ σ t hσ1 (by linarith)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hT := T_ge hX
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have h1 : Real.log ((q : ℝ) * (|t| + 2)) = Real.log q + Real.log (|t| + 2) :=
    Real.log_mul (by linarith) (by linarith)
  have h2 : Real.log q ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (|t| + 2) ≤ 2 * Real.log (3 * X) := by
    have h5 : |t| + 2 ≤ (3 * X) ^ 2 := by nlinarith
    calc Real.log (|t| + 2) ≤ Real.log ((3 * X) ^ 2) := Real.log_le_log (by linarith) h5
      _ = 2 * Real.log (3 * X) := by rw [Real.log_pow]; norm_num
  have h4 : 0 ≤ Real.log ((q : ℝ) + 2) := Real.log_nonneg (by linarith)
  unfold Hq
  rw [h1] at h
  linarith

/-- **UpperL** (n73), from `LRight` (n25). -/
theorem main (hLR : ArcsMSPlan.LRight) : ArcsMSInvL.UpperL := by
  intro hF X hX q _ χ s hs1 hs2 hs3
  have hs : s = ((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * I := (Complex.re_add_im s).symm
  rw [hs]
  rcases le_or_gt s.re 1 with h | h
  · exact left_bound hF hX q χ s.re s.im hs1 h hs2 hs3
  · exact right_bound hLR hX q χ s.re s.im h.le hs2 hs3

end UpperL739

