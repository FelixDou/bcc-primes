import TypeIPieces972
import CofPins

/-!
# VrFactor (n160) from the closed pins SRPart (n62), SRRough (n90), SRUnique (n92)

Fresh namespace `VrProof990`. Imports only the frozen files `TypeIPieces972` (with `TypeIShared972`)
and `CofPins`. No frozen definition is restated.

Route: `Vr` sums `[r ∣ z, (z,N)=1] normW(z)/φ(z)` over `1 ≤ z ≤ Q`. Each nonzero `z` splits as
`z = t v` with `t = sPart Z z` (smooth) and `v = rPart Z z` (rough), and then the summand is
`A(t) C(v)`, where `A` is the smoothFactor summand divided by `τ₄(y0)` and `C(v)` is
`[(v,N)=1] J(v)/φ(v)`. The map `z ↦ (t, v)` is a bijection between the nonzero terms on
`[1,Q]` and on `[1,T] × [1,U²]` (`T = ⌊x^(1/50)⌋`, `U = ⌊x^(1/5)⌋`), because `T U² ≤ Q`.
Finally `∑_{v ≤ U²} C(v) = pairSum` by the convolution reindexing `(v, d) ↦ (d, v/d)`.
-/

noncomputable section
open Classical Finset

namespace VrProof990

open CofTypeI959 ArcsAL

/-- Every prime factor is at most `Z`. -/
def Sm (Z : ℝ) (a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ Z

/-- Every prime factor exceeds `Z`. -/
def Rg (Z : ℝ) (b : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ b → Z < (p : ℝ)

lemma coprime_of (Z : ℝ) {a b : ℕ} (ha : Sm Z a) (hb : Rg Z b) : Nat.Coprime a b :=
  Nat.coprime_of_dvd fun k hk hka hkb => absurd (ha k hk hka) (not_le.mpr (hb k hk hkb))

lemma sm_mul {Z : ℝ} {a b : ℕ} (ha : Sm Z a) (hb : Sm Z b) : Sm Z (a * b) := by
  intro p hp hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact ha p hp h
  · exact hb p hp h

lemma rg_mul {Z : ℝ} {a b : ℕ} (ha : Rg Z a) (hb : Rg Z b) : Rg Z (a * b) := by
  intro p hp hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact ha p hp h
  · exact hb p hp h

lemma rg_one (Z : ℝ) : Rg Z 1 := by
  intro p hp hd
  exact absurd (Nat.dvd_one.mp hd) hp.ne_one

lemma sm_of_le {Z : ℝ} {B : ℕ} (hB : 1 ≤ B) (hBZ : (B : ℝ) ≤ Z) : Sm Z B := by
  intro p _ hd
  have : p ≤ B := Nat.le_of_dvd (by omega) hd
  calc (p : ℝ) ≤ B := by exact_mod_cast this
    _ ≤ Z := hBZ

lemma sm_of_supp {Z : ℝ} {B y : ℕ} (hB : 1 ≤ B) (hBZ : (B : ℝ) ≤ Z) (hy : supportedOn B y) :
    Sm Z y := by
  intro p hp hd
  have hy1 : 1 ≤ y := hy.1
  have hmem : p ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  exact sm_of_le hB hBZ p hp (hy.2 p hmem)

/-- Smoothness in the frozen sense is `1 ≤ t` plus `Sm`. -/
lemma smooth_iff (hR : CofPins.SRRough) (hU : CofPins.SRUnique) (Z : ℝ) (t : ℕ) :
    smooth Z t ↔ 1 ≤ t ∧ Sm Z t := by
  unfold smooth
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun p hp hd => ?_⟩
    rw [← h2] at hd
    exact (hR Z t p h1 hp).1 hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := (hU Z t 1 h2 (rg_one Z)).1
    simpa using this

/-- Smooth/rough decomposition of `z ≥ 1`. -/
lemma decomp (hP : CofPins.SRPart) (hR : CofPins.SRRough) (Z : ℝ) {z : ℕ} (hz : 1 ≤ z) :
    sPart Z z * rPart Z z = z ∧ Sm Z (sPart Z z) ∧ Rg Z (rPart Z z) ∧
      1 ≤ sPart Z z ∧ 1 ≤ rPart Z z := by
  have h := (hP Z z).1
  refine ⟨h, fun p hp hd => (hR Z z p hz hp).1 hd, fun p hp hd => (hR Z z p hz hp).2 hd, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (sPart Z z) with h0 | h0
    · rw [h0, zero_mul] at h; omega
    · exact h0
  · rcases Nat.eq_zero_or_pos (rPart Z z) with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0

/-- Support of `H`: a nonzero value needs `m ≤ E²`. -/
lemma H_supp {Z E : ℝ} {g : ℕ → ℂ} {m : ℕ} (h : H Z E g m ≠ 0) : (m : ℝ) ≤ E * E := by
  unfold H at h
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hc : smooth Z s ∧ (s : ℝ) ≤ E ∧ smooth Z (m / s) ∧ ((m / s : ℕ) : ℝ) ≤ E
  · have hsd : s ∣ m := Nat.dvd_of_mem_divisors hs
    have h0 : (0 : ℝ) ≤ ((m / s : ℕ) : ℝ) := Nat.cast_nonneg _
    have hE : (0 : ℝ) ≤ E := le_trans (Nat.cast_nonneg s) hc.2.1
    calc (m : ℝ) = (s : ℝ) * ((m / s : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hsd]
      _ ≤ E * E := mul_le_mul hc.2.1 hc.2.2.2 h0 hE
  · exact absurd (if_neg hc) hne

/-- Support of `aU`. -/
lemma aU_supp {x κ : ℝ} {d : ℕ} (h : CofPlan.aU x κ d ≠ 0) :
    1 ≤ d ∧ (d : ℝ) ≤ x ^ (1 / 5 : ℝ) ∧ Rg (Rough.Zc x κ) d := by
  unfold CofPlan.aU CofPlan.muLe at h
  by_cases hd : (d : ℝ) ≤ x ^ (1 / 5 : ℝ)
  · rw [if_pos hd] at h
    have hmu : CofPlan.mu d ≠ 0 := left_ne_zero_of_mul h
    have hrz : ArcsMS.RZ (Rough.Zc x κ) d ≠ 0 := right_ne_zero_of_mul h
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hmu (by simp [CofPlan.mu])
    refine ⟨Nat.one_le_iff_ne_zero.mpr hd0, hd, ?_⟩
    intro p hp hpd
    unfold ArcsMS.RZ at hrz
    by_cases hall : ∀ q ∈ d.primeFactors, Rough.Zc x κ < (q : ℝ)
    · exact hall p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩)
    · exact absurd (if_neg hall) hrz
  · rw [if_neg hd, zero_mul] at h
    exact absurd rfl h

/-- Support of `aU ⋆ aU`. -/
lemma conv_supp {x κ : ℝ} {v : ℕ}
    (h : CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ) v ≠ 0) :
    1 ≤ v ∧ v ≤ ⌊x ^ (1 / 5 : ℝ)⌋₊ * ⌊x ^ (1 / 5 : ℝ)⌋₊ ∧ Rg (Rough.Zc x κ) v := by
  unfold CofPlan.conv at h
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hv : v = d * (v / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  obtain ⟨hd1, hdU, hdR⟩ := aU_supp (left_ne_zero_of_mul hne)
  obtain ⟨he1, heU, heR⟩ := aU_supp (right_ne_zero_of_mul hne)
  rw [hv]
  refine ⟨?_, Nat.mul_le_mul (Nat.le_floor hdU) (Nat.le_floor heU), rg_mul hdR heR⟩
  have := Nat.mul_le_mul hd1 he1
  simpa using this

/-- `E² = x^(1/50)`. -/
lemma EE (x : ℝ) (hx : 1 ≤ x) : x ^ (1 / 100 : ℝ) * x ^ (1 / 100 : ℝ) = x ^ (1 / 50 : ℝ) := by
  rw [← Real.rpow_add (by linarith)]; norm_num

/-- The complete product cutoff: `T U² ≤ Q`. -/
lemma cut (x : ℝ) (hx : 1 ≤ x) :
    ⌊x ^ (1 / 50 : ℝ)⌋₊ * (⌊x ^ (1 / 5 : ℝ)⌋₊ * ⌊x ^ (1 / 5 : ℝ)⌋₊) ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := by
  have hx0 : 0 < x := by linarith
  apply Nat.le_floor
  push_cast
  have h1 : (⌊x ^ (1 / 50 : ℝ)⌋₊ : ℝ) ≤ x ^ (1 / 50 : ℝ) := Nat.floor_le (by positivity)
  have h2 : (⌊x ^ (1 / 5 : ℝ)⌋₊ : ℝ) ≤ x ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
  have h3 : x ^ (1 / 50 : ℝ) * (x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ)) = x ^ (21 / 50 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have h4 : x ^ (21 / 50 : ℝ) ≤ x ^ (9 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc (⌊x ^ (1 / 50 : ℝ)⌋₊ : ℝ) * ((⌊x ^ (1 / 5 : ℝ)⌋₊ : ℝ) * (⌊x ^ (1 / 5 : ℝ)⌋₊ : ℝ))
      ≤ x ^ (1 / 50 : ℝ) * (x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ)) := by
        apply mul_le_mul h1 (mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = x ^ (21 / 50 : ℝ) := h3
    _ ≤ x ^ (9 / 20 : ℝ) := h4

/-- The convolution reindexing: `pairSum` is the `J`-sum over `v ≤ M` for any `M ≥ U²`. -/
lemma pair_eq (x κ : ℝ) (N M : ℕ) (hM : ⌊x ^ (1 / 5 : ℝ)⌋₊ * ⌊x ^ (1 / 5 : ℝ)⌋₊ ≤ M) :
    pairSum x κ N = ∑ v ∈ Icc 1 M, if Nat.Coprime v N then
      CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ) v / (v.totient : ℝ) else 0 := by
  have h1 : (∑ v ∈ Icc 1 M, if Nat.Coprime v N then
      CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ) v / (v.totient : ℝ) else 0) =
      ∑ q ∈ (Icc 1 M).sigma (fun v => v.divisors),
        (if Nat.Coprime q.1 N then
          CofPlan.aU x κ q.2 * CofPlan.aU x κ (q.1 / q.2) / (q.1.totient : ℝ) else 0) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold CofPlan.conv
    split_ifs
    · rw [Finset.sum_div]
    · simp
  have h2 : pairSum x κ N = ∑ p ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊ ×ˢ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊,
      (if Nat.Coprime (p.1 * p.2) N then
        CofPlan.aU x κ p.1 * CofPlan.aU x κ p.2 / ((p.1 * p.2).totient : ℝ) else 0) := by
    rw [Finset.sum_product]; rfl
  rw [h1, h2]
  symm
  refine Finset.sum_bij_ne_zero (fun q _ _ => (q.2, q.1 / q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨v, d⟩ hq hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    dsimp only at hne
    have hc : Nat.Coprime v N := by
      by_contra hc; exact hne (if_neg hc)
    have hn : CofPlan.aU x κ d * CofPlan.aU x κ (v / d) ≠ 0 := by
      intro h0; apply hne; rw [if_pos hc, h0, zero_div]
    obtain ⟨hd1, hdU, -⟩ := aU_supp (left_ne_zero_of_mul hn)
    obtain ⟨he1, heU, -⟩ := aU_supp (right_ne_zero_of_mul hn)
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hd1, Nat.le_floor hdU⟩, ⟨he1, Nat.le_floor heU⟩⟩
  · rintro ⟨v1, d1⟩ hq1 _ ⟨v2, d2⟩ hq2 _ heq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hq1 hq2
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, h2⟩ := heq
    have : v1 = v2 := by
      rw [← Nat.mul_div_cancel' hq1.2.1, ← Nat.mul_div_cancel' hq2.2.1, h2]
    subst this; rfl
  · rintro ⟨d, e⟩ hp hne
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    dsimp only at hne
    have hc : Nat.Coprime (d * e) N := by
      by_contra hc; exact hne (if_neg hc)
    have hn : CofPlan.aU x κ d * CofPlan.aU x κ e ≠ 0 := by
      intro h0; apply hne; rw [if_pos hc, h0, zero_div]
    obtain ⟨hd1, -, -⟩ := aU_supp (left_ne_zero_of_mul hn)
    obtain ⟨he1, -, -⟩ := aU_supp (right_ne_zero_of_mul hn)
    have hd0 : 0 < d := by omega
    have hde : d * e / d = e := Nat.mul_div_cancel_left e hd0
    refine ⟨⟨d * e, d⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨⟨?_, le_trans (Nat.mul_le_mul hp.1.2 hp.2.2) hM⟩, dvd_mul_right d e,
        Nat.mul_ne_zero (by omega) (by omega)⟩
      have := Nat.mul_le_mul hd1 he1
      simpa using this
    · dsimp only
      rw [hde]
      exact hne
    · dsimp only
      rw [hde]
  · rintro ⟨v, d⟩ hq _
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
    dsimp only
    rw [Nat.mul_div_cancel' hq.2.1]

/-- The smooth summand, divided by `τ₄(y0)`. -/
def Aterm (x κ : ℝ) (g : ℕ → ℂ) (B y0 r N t : ℕ) : ℂ :=
  (if smooth (Rough.Zc x κ) t ∧ Nat.Coprime t (B * N) ∧ r ∣ t then
      H (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) g (y0 * t) / (t.totient : ℂ) else 0) /
    (TypeI.tau 4 y0 : ℂ)

/-- The rough summand `[(v,N)=1] J(v)/φ(v)`. -/
def Cterm (x κ : ℝ) (N v : ℕ) : ℂ :=
  (((if Nat.Coprime v N then
      CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ) v / (v.totient : ℝ) else 0 : ℝ)) : ℂ)

/-- The summand of `Vr`. -/
def Gterm (x κ : ℝ) (g : ℕ → ℂ) (B y0 r N z : ℕ) : ℂ :=
  if r ∣ z ∧ Nat.Coprime z N then normW x κ g B y0 z / ((z.totient : ℝ) : ℂ) else 0

lemma A_supp {x κ : ℝ} {g : ℕ → ℂ} {B y0 r N t : ℕ} (hx : 1 ≤ x) (hy01 : 1 ≤ y0)
    (h : Aterm x κ g B y0 r N t ≠ 0) :
    smooth (Rough.Zc x κ) t ∧ t ≤ ⌊x ^ (1 / 50 : ℝ)⌋₊ := by
  unfold Aterm at h
  by_cases hc : smooth (Rough.Zc x κ) t ∧ Nat.Coprime t (B * N) ∧ r ∣ t
  · rw [if_pos hc] at h
    refine ⟨hc.1, ?_⟩
    have hH : H (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) g (y0 * t) ≠ 0 := by
      intro h0; apply h; rw [h0, zero_div, zero_div]
    have h1 := H_supp hH
    rw [EE x hx] at h1
    apply Nat.le_floor
    have h2 : t ≤ y0 * t := Nat.le_mul_of_pos_left t (by omega)
    calc (t : ℝ) ≤ ((y0 * t : ℕ) : ℝ) := by exact_mod_cast h2
      _ ≤ x ^ (1 / 50 : ℝ) := h1
  · rw [if_neg hc, zero_div] at h
    exact absurd rfl h

lemma C_supp {x κ : ℝ} {N v : ℕ} (h : Cterm x κ N v ≠ 0) :
    CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ) v ≠ 0 := by
  unfold Cterm at h
  intro h0; apply h
  split_ifs <;> simp [h0]

/-- The term identity at `z = t v` with `t` smooth and `v` rough. -/
lemma term_eq (hR : CofPins.SRRough) (hU : CofPins.SRUnique) (x κ : ℝ) (g : ℕ → ℂ)
    (B y0 r N t v : ℕ) (hZB : Sm (Rough.Zc x κ) B) (hZy : Sm (Rough.Zc x κ) y0)
    (hZr : Sm (Rough.Zc x κ) r) (hy01 : 1 ≤ y0)
    (hSt : Sm (Rough.Zc x κ) t) (hRv : Rg (Rough.Zc x κ) v) (ht1 : 1 ≤ t) (hv1 : 1 ≤ v) :
    Gterm x κ g B y0 r N (t * v) = Aterm x κ g B y0 r N t * Cterm x κ N v := by
  have hsm : smooth (Rough.Zc x κ) t := (smooth_iff hR hU _ t).mpr ⟨ht1, hSt⟩
  have htv : Nat.Coprime t v := coprime_of _ hSt hRv
  have hvB : Nat.Coprime v B := (coprime_of _ hZB hRv).symm
  have hrv : Nat.Coprime r v := coprime_of _ hZr hRv
  have hdvd : r ∣ t * v ↔ r ∣ t :=
    ⟨fun h => hrv.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h v⟩
  have hzN : Nat.Coprime (t * v) N ↔ Nat.Coprime t N ∧ Nat.Coprime v N :=
    Nat.coprime_mul_iff_left
  have hzB : Nat.Coprime (t * v) B ↔ Nat.Coprime t B := by
    rw [Nat.coprime_mul_iff_left]; exact ⟨fun h => h.1, fun h => ⟨h, hvB⟩⟩
  have htBN : Nat.Coprime t (B * N) ↔ Nat.Coprime t B ∧ Nat.Coprime t N :=
    Nat.coprime_mul_iff_right
  have hsp : sPart (Rough.Zc x κ) (y0 * (t * v)) = y0 * t := by
    rw [← mul_assoc]; exact (hU _ (y0 * t) v (sm_mul hZy hSt) hRv).1
  have hrp : rPart (Rough.Zc x κ) (y0 * (t * v)) = v := by
    rw [← mul_assoc]; exact (hU _ (y0 * t) v (sm_mul hZy hSt) hRv).2
  have hz0 : y0 * (t * v) ≠ 0 :=
    Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (by omega))
  have hz1 : 1 ≤ t * v := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hW : W x κ g (y0 * (t * v)) =
      H (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) g (y0 * t) *
        ((CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ) v : ℝ) : ℂ) := by
    unfold W; rw [if_neg hz0, hsp, hrp]; rfl
  have hphi : (t * v).totient = t.totient * v.totient := Nat.totient_mul htv
  unfold Gterm Aterm Cterm normW
  rw [hW, hphi]
  simp only [hdvd, hzN, hzB, htBN, hz1, hsm, true_and]
  by_cases h1 : r ∣ t
  · by_cases h2 : Nat.Coprime t N
    · by_cases h3 : Nat.Coprime v N
      · by_cases h4 : Nat.Coprime t B
        · rw [if_pos (show r ∣ t ∧ Nat.Coprime t N ∧ Nat.Coprime v N from ⟨h1, h2, h3⟩),
            if_pos h4,
            if_pos (show (Nat.Coprime t B ∧ Nat.Coprime t N) ∧ r ∣ t from ⟨⟨h4, h2⟩, h1⟩),
            if_pos h3]
          push_cast
          ring
        · rw [if_pos (show r ∣ t ∧ Nat.Coprime t N ∧ Nat.Coprime v N from ⟨h1, h2, h3⟩),
            if_neg h4, if_neg (show ¬((Nat.Coprime t B ∧ Nat.Coprime t N) ∧ r ∣ t) from
              fun h => h4 h.1.1)]
          simp
      · rw [if_neg (show ¬(r ∣ t ∧ Nat.Coprime t N ∧ Nat.Coprime v N) from fun h => h3 h.2.2),
          if_neg h3]
        simp
    · rw [if_neg (show ¬(r ∣ t ∧ Nat.Coprime t N ∧ Nat.Coprime v N) from fun h => h2 h.2.1),
        if_neg (show ¬((Nat.Coprime t B ∧ Nat.Coprime t N) ∧ r ∣ t) from fun h => h2 h.1.2)]
      simp
  · rw [if_neg (show ¬(r ∣ t ∧ Nat.Coprime t N ∧ Nat.Coprime v N) from fun h => h1 h.1),
      if_neg (show ¬((Nat.Coprime t B ∧ Nat.Coprime t N) ∧ r ∣ t) from fun h => h1 h.2)]
    simp

/-- VrFactor, assuming the frozen pins SRPart (n62), SRRough (n90), SRUnique (n92). -/
theorem vrFactor (hP : CofPins.SRPart) (hR : CofPins.SRRough) (hU : CofPins.SRUnique) :
    CofTypeI959.VrFactor := by
  intro x κ g B y0 r N hx hB1 hBZ hy0 hr1 hrZ
  have hZB : Sm (Rough.Zc x κ) B := sm_of_le hB1 hBZ
  have hZy : Sm (Rough.Zc x κ) y0 := sm_of_supp hB1 hBZ hy0
  have hZr : Sm (Rough.Zc x κ) r := sm_of_le hr1 hrZ
  have hy01 : 1 ≤ y0 := hy0.1
  have hL : TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (normW x κ g B y0) r N =
      ∑ z ∈ Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊, Gterm x κ g B y0 r N z := by
    unfold TypeI.Vr
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold Gterm
    split_ifs <;> rfl
  have hRt : smoothFactor x κ g B y0 r N * (pairSum x κ N : ℂ) =
      ∑ p ∈ Icc 1 ⌊x ^ (1 / 50 : ℝ)⌋₊ ×ˢ Icc 1 (⌊x ^ (1 / 5 : ℝ)⌋₊ * ⌊x ^ (1 / 5 : ℝ)⌋₊),
        Aterm x κ g B y0 r N p.1 * Cterm x κ N p.2 := by
    rw [pair_eq x κ N (⌊x ^ (1 / 5 : ℝ)⌋₊ * ⌊x ^ (1 / 5 : ℝ)⌋₊) le_rfl, Complex.ofReal_sum,
      Finset.sum_product]
    unfold smoothFactor
    rw [Finset.sum_div, Finset.sum_mul_sum]
    rfl
  rw [hL, hRt]
  refine Finset.sum_bij_ne_zero
    (fun z _ _ => (sPart (Rough.Zc x κ) z, rPart (Rough.Zc x κ) z)) ?_ ?_ ?_ ?_
  · intro z hz hne
    have hz1 : 1 ≤ z := (Finset.mem_Icc.mp hz).1
    obtain ⟨hm, hs, hr, hs1, hr1⟩ := decomp hP hR (Rough.Zc x κ) hz1
    have hG := term_eq hR hU x κ g B y0 r N _ _ hZB hZy hZr hy01 hs hr hs1 hr1
    rw [hm] at hG
    rw [hG] at hne
    obtain ⟨-, htT⟩ := A_supp hx hy01 (left_ne_zero_of_mul hne)
    obtain ⟨-, hvM, -⟩ := conv_supp (C_supp (right_ne_zero_of_mul hne))
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hs1, htT⟩, ⟨hr1, hvM⟩⟩
  · intro z1 _ _ z2 _ _ heq
    simp only [Prod.mk.injEq] at heq
    calc z1 = sPart (Rough.Zc x κ) z1 * rPart (Rough.Zc x κ) z1 := (hP _ z1).1.symm
      _ = sPart (Rough.Zc x κ) z2 * rPart (Rough.Zc x κ) z2 := by rw [heq.1, heq.2]
      _ = z2 := (hP _ z2).1
  · rintro ⟨t, v⟩ hp hne
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    dsimp only at hne
    obtain ⟨hsm, -⟩ := A_supp hx hy01 (left_ne_zero_of_mul hne)
    obtain ⟨ht1, hSt⟩ := (smooth_iff hR hU _ t).mp hsm
    obtain ⟨hv1, -, hRv⟩ := conv_supp (C_supp (right_ne_zero_of_mul hne))
    have hG := term_eq hR hU x κ g B y0 r N t v hZB hZy hZr hy01 hSt hRv ht1 hv1
    refine ⟨t * v, ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
      calc t * v ≤ ⌊x ^ (1 / 50 : ℝ)⌋₊ * (⌊x ^ (1 / 5 : ℝ)⌋₊ * ⌊x ^ (1 / 5 : ℝ)⌋₊) :=
            Nat.mul_le_mul hp.1.2 hp.2.2
        _ ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := cut x hx
    · rw [hG]; exact hne
    · rw [(hU _ t v hSt hRv).1, (hU _ t v hSt hRv).2]
  · intro z hz _
    have hz1 : 1 ≤ z := (Finset.mem_Icc.mp hz).1
    obtain ⟨hm, hs, hr, hs1, hr1⟩ := decomp hP hR (Rough.Zc x κ) hz1
    have hG := term_eq hR hU x κ g B y0 r N _ _ hZB hZy hZr hy01 hs hr hs1 hr1
    rw [hm] at hG
    exact hG

end VrProof990
