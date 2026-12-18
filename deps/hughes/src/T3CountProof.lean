import Cof2T3

/-! Local proof of `Cof2T3.T3Count` (n90), following the written proof n96
(here `c1 = 12`, `x0 = exp 1`). Fresh namespace; no frozen definition is restated. -/

namespace Cof2T3CountProof

open Dirty EngineEnd Finset Cof2Plan Cof2T3

lemma rho_gt_one {J : ℕ} (hJ : 1 ≤ J) : 1 < rho J := by
  unfold rho
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have : (0:ℝ) < 1 / (J:ℝ) := by positivity
  linarith

lemma rho_le_two {J : ℕ} (hJ : 1 ≤ J) : rho J ≤ 2 := by
  unfold rho
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have : 1 / (J:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hJ'
  linarith

lemma cU_zero {U : ℝ} {k : ℕ} (hk : (k:ℝ) ≤ U) : cU U k = 0 := by
  unfold cU
  apply Finset.sum_eq_zero
  intro l hl
  have hlk : l ≤ k := Nat.divisor_le hl
  have : (l:ℝ) ≤ U := le_trans (by exact_mod_cast hlk) hk
  simp [not_lt.mpr this]

lemma term_zero_d {X : Data} {ξ γ : ℕ → ℂ} {fa : ℕ} {ν : ℤ} {x κ : ℝ} {d k : ℕ}
    (h : (d:ℝ) ≤ x ^ (1/5:ℝ)) : term X ξ γ fa ν x κ d k = 0 := by
  unfold term coef
  rw [if_neg (not_lt.mpr h)]
  simp

lemma term_zero_k {X : Data} {ξ γ : ℕ → ℂ} {fa : ℕ} {ν : ℤ} {x κ : ℝ} {d k : ℕ}
    (h : (k:ℝ) ≤ x ^ (1/5:ℝ)) : term X ξ γ fa ν x κ d k = 0 := by
  unfold term coef
  rw [cU_zero h]
  simp

lemma mem_Pairs {x : ℝ} (hx : 0 ≤ x) (d k : ℕ) :
    (d, k) ∈ Pairs x ↔ x < ((d * k : ℕ) : ℝ) ∧ ((d * k : ℕ) : ℝ) ≤ 2 * x := by
  simp only [Pairs, Finset.mem_biUnion, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, h3, _⟩
    subst h3
    exact ⟨(Nat.floor_lt hx).mp h1, (Nat.le_floor_iff (by linarith)).mp h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨d * k, ⟨(Nat.floor_lt hx).mpr h1, (Nat.le_floor_iff (by linarith)).mpr h2⟩, rfl, ?_⟩
    intro h0
    rw [h0] at h1
    simp at h1
    linarith

/-- The cell property `ρ^{i-1} < d ≤ ρ^i`, `i = cellIdx J d`, for every `d ≥ 1` (also `d = 1`, `i = 0`). -/
lemma cell_mem {J d : ℕ} (hJ : 1 ≤ J) (hd : 1 ≤ d) : cLo J d < (d:ℝ) ∧ (d:ℝ) ≤ cHi J d := by
  have hρ1 := rho_gt_one hJ
  have hρ0 : 0 < rho J := by linarith
  have hlρ : 0 < Real.log (rho J) := Real.log_pos hρ1
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hld : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hq0 : 0 ≤ Real.log d / Real.log (rho J) := div_nonneg hld hlρ.le
  have hqe : Real.log d = Real.log d / Real.log (rho J) * Real.log (rho J) := by
    rw [div_mul_cancel₀ _ hlρ.ne']
  have h1 : Real.log d / Real.log (rho J) ≤ (cellIdx J d : ℝ) := Nat.le_ceil _
  have h2 : (cellIdx J d : ℝ) < Real.log d / Real.log (rho J) + 1 := Nat.ceil_lt_add_one hq0
  constructor
  · unfold cLo
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hρ0 _) hd0, Real.log_rpow hρ0, hqe]
    exact mul_lt_mul_of_pos_right (by linarith) hlρ
  · unfold cHi
    rw [← Real.log_le_log_iff hd0 (Real.rpow_pos_of_pos hρ0 _), Real.log_rpow hρ0, hqe]
    exact mul_le_mul_of_nonneg_right h1 hlρ.le

/-- Conversely, `ρ^{i-1} < d ≤ ρ^i` gives `cellIdx J d = i`. -/
lemma cellIdx_eq {J d i : ℕ} (hJ : 1 ≤ J) (hd : 1 ≤ d)
    (h1 : rho J ^ ((i:ℝ) - 1) < (d:ℝ)) (h2 : (d:ℝ) ≤ rho J ^ (i:ℝ)) : cellIdx J d = i := by
  have hρ1 := rho_gt_one hJ
  have hρ0 : 0 < rho J := by linarith
  have hlρ : 0 < Real.log (rho J) := Real.log_pos hρ1
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hρ0 _) hd0, Real.log_rpow hρ0] at h1
  rw [← Real.log_le_log_iff hd0 (Real.rpow_pos_of_pos hρ0 _), Real.log_rpow hρ0] at h2
  have hq1 : (i:ℝ) - 1 < Real.log d / Real.log (rho J) := by rw [lt_div_iff₀ hlρ]; exact h1
  have hq2 : Real.log d / Real.log (rho J) ≤ (i:ℝ) := by rw [div_le_iff₀ hlρ]; exact h2
  unfold cellIdx
  apply le_antisymm
  · exact Nat.ceil_le.mpr hq2
  · have h3 : (i:ℝ) - 1 < (⌈Real.log d / Real.log (rho J)⌉₊ : ℝ) := lt_of_lt_of_le hq1 (Nat.le_ceil _)
    have h4 : (i:ℝ) < (⌈Real.log d / Real.log (rho J)⌉₊ : ℝ) + 1 := by linarith
    have h5 : i < ⌈Real.log d / Real.log (rho J)⌉₊ + 1 := by exact_mod_cast h4
    omega

lemma hi_eq {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) : rho J ^ (i:ℝ) = rho J * rho J ^ ((i:ℝ) - 1) := by
  have hρ0 : 0 < rho J := by linarith [rho_gt_one hJ]
  rw [Real.rpow_sub_one hρ0.ne']
  field_simp

open Classical in
/-- The pairs of `Cells` in cell `i` are exactly the pairs of the rectangle sum at `(ρ^{i-1}, ρ^i)`. -/
lemma row_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) {x : ℝ} (hx : 0 ≤ x) (κ : ℝ) {J : ℕ}
    (hJ : 1 ≤ J) (i : ℕ) :
    ∑ p ∈ ((Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2)).filter
        (fun p : ℕ × ℕ => cellIdx J p.1 = i), term X ξ γ fa ν x κ p.1 p.2 =
      RectSum X ξ γ fa ν x κ (rho J ^ ((i:ℝ) - 1)) (rho J ^ (i:ℝ)) := by
  have hρ0 : 0 < rho J := by linarith [rho_gt_one hJ]
  have ha0 : 0 < rho J ^ ((i:ℝ) - 1) := Real.rpow_pos_of_pos hρ0 _
  have hb0 : 0 < rho J ^ (i:ℝ) := Real.rpow_pos_of_pos hρ0 _
  have hset : ((Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2)).filter
        (fun p : ℕ × ℕ => cellIdx J p.1 = i) =
      ((Icc 1 ⌊rho J ^ (i:ℝ)⌋₊).filter (fun d : ℕ => rho J ^ ((i:ℝ) - 1) < (d : ℝ))) ×ˢ
        ((Icc 1 ⌊2 * x / rho J ^ (i:ℝ)⌋₊).filter
          (fun k : ℕ => x / rho J ^ ((i:ℝ) - 1) < (k : ℝ))) := by
    ext ⟨d, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_Pairs hx]
    constructor
    · rintro ⟨⟨⟨hP1, _⟩, hI⟩, hc⟩
      have hdk : d * k ≠ 0 := by
        intro h0; rw [h0] at hP1; simp at hP1; linarith
      have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul hdk)
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul hdk)
      obtain ⟨hlo, hhi⟩ := cell_mem hJ hd
      unfold cLo at hlo
      unfold cHi at hhi
      unfold Cof2T3.Inner cLo cHi at hI
      rw [hc] at hlo hhi hI
      exact ⟨⟨⟨hd, Nat.le_floor hhi⟩, hlo⟩, ⟨⟨hk, Nat.le_floor hI.2⟩, hI.1⟩⟩
    · rintro ⟨⟨⟨hd1, hd2⟩, had⟩, ⟨⟨hk1, hk2⟩, hak⟩⟩
      have hdb : (d:ℝ) ≤ rho J ^ (i:ℝ) := le_trans (Nat.cast_le.mpr hd2) (Nat.floor_le hb0.le)
      have hkb : (k:ℝ) ≤ 2 * x / rho J ^ (i:ℝ) :=
        le_trans (Nat.cast_le.mpr hk2) (Nat.floor_le (by positivity))
      have hc : cellIdx J d = i := cellIdx_eq hJ hd1 had hdb
      have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
      have hd0 : (0:ℝ) ≤ d := by positivity
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hc⟩
      · rw [Nat.cast_mul]
        have h1 : x < k * rho J ^ ((i:ℝ) - 1) := (div_lt_iff₀ ha0).mp hak
        have h2 : (k:ℝ) * rho J ^ ((i:ℝ) - 1) < k * d := mul_lt_mul_of_pos_left had hk0
        linarith
      · rw [Nat.cast_mul]
        have h1 : (k:ℝ) * rho J ^ (i:ℝ) ≤ 2 * x := (le_div_iff₀ hb0).mp hkb
        have h2 : (d:ℝ) * k ≤ rho J ^ (i:ℝ) * k := mul_le_mul_of_nonneg_right hdb hk0.le
        linarith
      · unfold Cof2T3.Inner cLo cHi
        rw [hc]
        exact ⟨hak, hkb⟩
  rw [hset, Finset.sum_product]
  rfl

/-- A nonzero term of `Pairs x` makes the rectangle of its cell `RectOK`. -/
lemma rectOK_of {X : Data} {ξ γ : ℕ → ℂ} {fa : ℕ} {ν : ℤ} {x κ : ℝ} {J d k : ℕ} (hx : 1 ≤ x)
    (hJ : 1 ≤ J) (hP : (d, k) ∈ Pairs x) (hne : term X ξ γ fa ν x κ d k ≠ 0) :
    RectOK x (cLo J d) (cHi J d) := by
  have hx0 : 0 < x := by linarith
  have hU1 : 1 ≤ x ^ (1/5:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hU0 : 0 < x ^ (1/5:ℝ) := by linarith
  have hUx : x ^ (1/5:ℝ) * x ^ (4/5:ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
  have hdU : x ^ (1/5:ℝ) < d := by
    by_contra h; exact hne (term_zero_d (not_lt.mp h))
  have hkU : x ^ (1/5:ℝ) < k := by
    by_contra h; exact hne (term_zero_k (not_lt.mp h))
  rw [mem_Pairs hx0.le] at hP
  have hd : 1 ≤ d := by
    have : (1:ℝ) < d := lt_of_le_of_lt hU1 hdU
    exact_mod_cast this.le
  obtain ⟨hlo, hhi⟩ := cell_mem hJ hd
  have hρ1 := rho_gt_one hJ
  have hρ2 := rho_le_two hJ
  have hρ0 : 0 < rho J := by linarith
  have hlo0 : 0 < cLo J d := Real.rpow_pos_of_pos hρ0 _
  have hrel : cHi J d = rho J * cLo J d := by unfold cHi cLo; exact hi_eq hJ _
  have hle2 : rho J * cLo J d ≤ 2 * cLo J d := mul_le_mul_of_nonneg_right hρ2 hlo0.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrel] at hhi; linarith
  · rw [hrel]; exact lt_mul_of_one_lt_left hlo0 hρ1
  · rw [hrel]; exact hle2
  · have hd0 : (0:ℝ) < d := by exact_mod_cast hd
    have h1 : (d:ℝ) * x ^ (1/5:ℝ) < d * k := mul_lt_mul_of_pos_left hkU hd0
    have h2 : (d:ℝ) * k ≤ 2 * x := by rw [← Nat.cast_mul]; exact hP.2
    have h3 : cLo J d * x ^ (1/5:ℝ) < 2 * x ^ (4/5:ℝ) * x ^ (1/5:ℝ) := by
      calc cLo J d * x ^ (1/5:ℝ) < d * x ^ (1/5:ℝ) := mul_lt_mul_of_pos_right hlo hU0
        _ < d * k := h1
        _ ≤ 2 * x := h2
        _ = 2 * x ^ (4/5:ℝ) * x ^ (1/5:ℝ) := by linear_combination (-2) * hUx
    exact (lt_of_mul_lt_mul_right h3 hU0.le).le

/-- The count: with `J = ⌈L^B⌉`, `N = ⌈log(2x)/log ρ⌉`, `N + 1 ≤ 12 L^{B+1}`. -/
lemma count_bound {x B : ℝ} (hx : 2 ≤ x) (hL : 1 ≤ Real.log x) (hB : 0 ≤ B) :
    1 ≤ Jof x B ∧
      ((⌈Real.log (2 * x) / Real.log (rho (Jof x B))⌉₊ : ℕ) : ℝ) + 1 ≤ 12 * Real.log x ^ (B + 1) := by
  have hL0 : 0 < Real.log x := by linarith
  have hP1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL hB
  have hJ1 : Real.log x ^ B ≤ (Jof x B : ℝ) := Nat.le_ceil _
  have hJ2 : (Jof x B : ℝ) < Real.log x ^ B + 1 := Nat.ceil_lt_add_one (by linarith)
  have hJ : 1 ≤ Jof x B := by
    have : (1:ℝ) ≤ Jof x B := le_trans hP1 hJ1
    exact_mod_cast this
  refine ⟨hJ, ?_⟩
  have hj1 : (1:ℝ) ≤ Jof x B := le_trans hP1 hJ1
  have hj0 : (0:ℝ) < Jof x B := by linarith
  have hρ1 := rho_gt_one hJ
  have hρ0 : 0 < rho (Jof x B) := by linarith
  have hlρ : 1 / (2 * (Jof x B : ℝ)) ≤ Real.log (rho (Jof x B)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hρ0
    have hjne : (Jof x B : ℝ) ≠ 0 := hj0.ne'
    have hj1ne : (Jof x B : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 1 - (rho (Jof x B))⁻¹ = 1 / ((Jof x B : ℝ) + 1) := by
      unfold rho; field_simp; ring
    have h3 : 1 / (2 * (Jof x B : ℝ)) ≤ 1 / ((Jof x B : ℝ) + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hlρ0 : 0 < Real.log (rho (Jof x B)) := lt_of_lt_of_le (by positivity) hlρ
  have hl2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hl2x0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hq0 : 0 ≤ Real.log (2 * x) / Real.log (rho (Jof x B)) := div_nonneg hl2x0 hlρ0.le
  have hqb : Real.log (2 * x) / Real.log (rho (Jof x B)) ≤ 4 * (Jof x B : ℝ) * Real.log x := by
    rw [div_le_iff₀ hlρ0]
    have h4 : 4 * (Jof x B : ℝ) * Real.log x * (1 / (2 * (Jof x B : ℝ))) = 2 * Real.log x := by
      field_simp; ring
    have h5 : 4 * (Jof x B : ℝ) * Real.log x * (1 / (2 * (Jof x B : ℝ))) ≤
        4 * (Jof x B : ℝ) * Real.log x * Real.log (rho (Jof x B)) :=
      mul_le_mul_of_nonneg_left hlρ (by positivity)
    linarith
  have hN := Nat.ceil_lt_add_one hq0
  have hpow : Real.log x ^ (B + 1) = Real.log x ^ B * Real.log x := by
    rw [Real.rpow_add hL0, Real.rpow_one]
  rw [hpow]
  have hjL : 1 ≤ (Jof x B : ℝ) * Real.log x := by nlinarith
  have hj2 : (Jof x B : ℝ) ≤ 2 * Real.log x ^ B := by linarith
  have h5 : (Jof x B : ℝ) * Real.log x ≤ 2 * Real.log x ^ B * Real.log x :=
    mul_le_mul_of_nonneg_right hj2 hL0.le
  nlinarith

open Classical in
theorem t3count : T3Count := by
  intro κ Bsep fa ν _ hB _ _
  refine ⟨12, Real.exp 1, by norm_num, ?_⟩
  intro x hx X ξ γ B0 hB0 hrect
  have he2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hx2 : 2 ≤ x := le_trans he2 hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  obtain ⟨hJ, hcount⟩ := count_bound hx2 hL1 hB
  set J := Jof x Bsep with hJdef
  set N := ⌈Real.log (2 * x) / Real.log (rho J)⌉₊ with hNdef
  have hρ1 := rho_gt_one hJ
  have hlρ : 0 < Real.log (rho J) := Real.log_pos hρ1
  have hmaps : ∀ p ∈ (Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2),
      cellIdx J p.1 ∈ range (N + 1) := by
    rintro ⟨d, k⟩ hp
    rw [Finset.mem_filter, mem_Pairs hx0.le] at hp
    obtain ⟨⟨h1, h2⟩, _⟩ := hp
    have hdk : d * k ≠ 0 := by intro h0; rw [h0] at h1; simp at h1; linarith
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul hdk)
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul hdk)
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hdx : (d:ℝ) ≤ 2 * x := by
      rw [Nat.cast_mul] at h2
      have : (d:ℝ) * 1 ≤ d * k := mul_le_mul_of_nonneg_left hk1 (by linarith)
      linarith
    rw [Finset.mem_range, Nat.lt_succ_iff]
    unfold cellIdx
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hdx) hlρ.le
  have hrow : ∀ i ∈ range (N + 1),
      ‖∑ p ∈ ((Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2)).filter
        (fun p : ℕ × ℕ => cellIdx J p.1 = i), term X ξ γ fa ν x κ p.1 p.2‖ ≤ B0 := by
    intro i _
    by_cases hz : ∀ p ∈ ((Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2)).filter
        (fun p : ℕ × ℕ => cellIdx J p.1 = i), term X ξ γ fa ν x κ p.1 p.2 = 0
    · rw [Finset.sum_eq_zero hz, norm_zero]; exact hB0
    · push Not at hz
      obtain ⟨⟨d, k⟩, hp, hne⟩ := hz
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨hP, _⟩, hc⟩ := hp
      have hOK := rectOK_of (by linarith) hJ hP hne
      unfold cLo cHi at hOK
      simp only at hc
      rw [hc] at hOK
      rw [row_eq X ξ γ fa ν hx0.le κ hJ i]
      exact hrect _ _ hOK
  unfold Cells
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum hrow) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact mul_le_mul_of_nonneg_right hcount hB0

end Cof2T3CountProof
