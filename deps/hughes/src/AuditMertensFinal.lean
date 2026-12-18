import AuditMainFinal
import V1Root
import V2BridgeV1
import V2LocalProof
import VsumPinsProof
import Root382
import FirstProof
import FactorialProof
import Legendre380
import Correction380
import CorrectionBoundProof
import CorePinsProof
import N20Main

/-!
Outside audit of Mertens: thm:moment with Mertens' lower bound proved, not assumed.

Main's `AuditMainFinal` proved (eq:main) and the [LWW] corollary with the paper's analytic standing
input `v_0 ≤ V_i` (line 640) as a hypothesis on arbitrary bands. Here the bands are the paper's
`P_i = {p prime : e^{w_i} < p ≤ e^{c w_i}}` (line 640), and Mertens's closed V1/V2 supply the lower
bound, so that hypothesis disappears.

* `v1`, `v2`, `v2NonVac`: the frozen `MertensV1.V1`, `MertensV2.V2`, `MertensV2.V2NonVac` from the closed chain
 (n5 `Band.vsumPins`, n24 `MertensV1.v1_root`, n12 `MertensV2Proof.arith_of_pins`, n14 `MertensV2.root_of`,
 n15 `MertensV2Proof.nonvac_of_pins`).
* `v3`: the frozen `MertensV3.V3` (n22 `MertensV3.root382` over n10, n20 and their chain n3, n7, n16, n17, n19).
* `vb_lww_asymp`: line 640's `V_i = log c + o(1)` at the parameters of [LWW], uniformly in `i`.
* `lww_corollary_bands`: `0 ≤ M_R ≤ L^{-2RG}` at the parameters of [LWW] (`c = 2`, `w_i = L^{a_i}` with
 `1/10 < a_1 < ... < a_K < 1/5`), for the paper's bands; `BandHyp`, `v_0 ≤ V_i` and `log f ≤ w_i` are derived.
* `eq_main_bands`: (eq:main) for the paper's bands at any fixed `c ≥ 2`, under line 640's band conditions
 `log f ≤ w_i` and `w_{i+1} > c w_i`; `BandHyp` and `v_0 ≤ V_i` are derived.
* `corollaryBands_nonvac`, `eqMainBands_nonvac`: the hypotheses of each hold jointly above every threshold,
 with every `V_i > 0`.
-/

open Reg Count Dirty
open scoped ContDiff

namespace AuditMertensFinal

theorem v1 : MertensV1.V1 := MertensV1.v1_root Band.vsumPins

theorem v2 : MertensV2.V2 :=
  MertensV2.root_of (MertensV2Proof.arith_of_pins Band.vsumPins) v1

theorem v2NonVac : MertensV2.V2NonVac := MertensV2Proof.nonvac_of_pins Band.vsumPins

theorem v3 : MertensV3.V3 :=
  MertensV3.root382
    (MertensV3.first_of (MertensV3.factorialBounds_of MertensV3.corePins)
      (MertensV3.legendreComparison_of (MertensV3.correctionPins_of MertensV3.corePins))
      (MertensV3.correctionBound_of (MertensV3.correctionPins_of MertensV3.corePins)))
    (MertensV3.Transfer.partialSummation MertensV3.corePins Band.vsumPins)

/-- On a band given by the paper's formula, `V_i` of `sec:dirty` is the band sum of Mertens. -/
lemma vb_eq (X : Data) (i : Fin X.K) (c : ℝ)
    (h : X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) :
    Vb X i = Band.Vsum c (X.w i) := by
  show ∑ p ∈ (X.band i).filter Nat.Prime, (1 : ℝ) / p = _
  rw [h, Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.1 hp).2.1)]
  rfl

/-- Membership in a band given by the paper's formula. -/
lemma mem_of_eq (X : Data) (i : Fin X.K) (c : ℝ)
    (h : X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) (p : ℕ) :
    p ∈ X.band i ↔ p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  rw [h]
  exact Band.mem_band c (X.w i) p

/-- Disjointness from separation: if `c w_i < w_j` whenever `i < j`, the paper's bands are disjoint. -/
lemma disjoint_of_sep (X : Data) (c : ℝ)
    (h : ∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hsep : ∀ i j, i < j → c * X.w i ≤ X.w j) :
    ∀ i j, i ≠ j → Disjoint (X.band i) (X.band j) := by
  have key : ∀ i j, i < j → ∀ p, p ∈ X.band i → p ∈ X.band j → False := by
    intro i j hij p hpi hpj
    have h1 := ((mem_of_eq X i c (h i) p).1 hpi).2.2
    have h2 := ((mem_of_eq X j c (h j) p).1 hpj).2.1
    have h3 : Real.exp (c * X.w i) ≤ Real.exp (X.w j) := Real.exp_le_exp.2 (hsep i j hij)
    linarith
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt p hpi hpj
  · exact key j i hlt p hpj hpi

/-- From the paper's `w_{i+1} > c w_i` (line 640), with `c ≥ 1` and `w_i ≥ 0`: `c w_i < w_j` whenever `i < j`. -/
lemma sep_of_succ (X : Data) (c : ℝ) (hc1 : 1 ≤ c) (hw0 : ∀ i, 0 ≤ X.w i)
    (hs : ∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) :
    ∀ i j : Fin X.K, i < j → c * X.w i < X.w j := by
  have key : ∀ n : ℕ, ∀ i j : Fin X.K, (i : ℕ) + 1 + n = j → c * X.w i < X.w j := by
    intro n
    induction n with
    | zero => intro i j h; exact hs i j (by simpa using h)
    | succ n ih =>
      intro i j h
      have hlt : (i : ℕ) + 1 + n < X.K := by have := j.isLt; omega
      have h1 := ih i ⟨(i : ℕ) + 1 + n, hlt⟩ rfl
      have h2 := hs ⟨(i : ℕ) + 1 + n, hlt⟩ j (by show (i : ℕ) + 1 + n + 1 = j; omega)
      have h3 : X.w ⟨(i : ℕ) + 1 + n, hlt⟩ ≤ c * X.w ⟨(i : ℕ) + 1 + n, hlt⟩ :=
        le_mul_of_one_le_left (hw0 _) hc1
      linarith
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  exact key ((j : ℕ) - (i : ℕ) - 1) i j (by omega)

/-- Line 640's `V_i = log c + o(1)` for the paper's bands at the parameters of [LWW] (`c = 2`,
`w_i = L^{a_i}`), uniformly in `i`: `|V_i - log 2| ≤ ε` for every `i` once `L` is large. -/
theorem vb_lww_asymp (K : ℕ) (hK : 1 ≤ K) (a : Fin K → ℝ) (ha : StrictMono a)
    (ha' : ∀ i, (1 / 10 : ℝ) < a i ∧ a i < 1 / 5) (ε : ℝ) (hε : 0 < ε) :
    ∃ L5 : ℝ, ∀ (X : Data) (L : ℝ) (hXK : X.K = K), L5 ≤ L →
      (∀ i, X.w i = L ^ (a (Fin.cast hXK i))) →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      ∀ i, |Vb X i - Real.log 2| ≤ ε := by
  obtain ⟨W0, hW0⟩ := v3.2.2 2 (by norm_num) ε hε
  obtain ⟨v0, L4, -, hL4⟩ := v2.2.2 K hK a ha ha'
  have hm0 : (0 : ℝ) ≤ max W0 1 := le_trans zero_le_one (le_max_right _ _)
  refine ⟨max L4 ((max W0 1) ^ (10 : ℕ)), ?_⟩
  intro X L hXK hL hw hband i
  have hLm : (max W0 1) ^ (10 : ℕ) ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hi, -, -, -⟩ := hL4 L (le_trans (le_max_left _ _) hL)
  have h1 : max W0 1 ≤ L ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg hm0 10) hLm (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have he : ((max W0 1) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = max W0 1 := by
      rw [show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hm0 (by norm_num)
    rwa [he] at h
  have h2 : L ^ (1 / 10 : ℝ) ≤ X.w i := by
    rw [hw i]
    have := hi (Fin.cast hXK i)
    rwa [Real.log_exp] at this
  rw [vb_eq X i 2 (hband i)]
  exact hW0 _ (le_trans (le_max_left _ _) (le_trans h1 h2))

/-- The [LWW] corollary for the paper's bands (`c = 2`, `w_i = L^{a_i}`): Mertens is proved, not assumed. -/
theorem lww_corollary_bands (K : ℕ) (G A0 cY cθ ηm : ℝ) (ψ : ℝ → ℝ) (a : Fin K → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hG : 0 < G) (hA0 : G + 3 < A0) (hK : 200 * (G + 3) < (K : ℝ)) (hcY : 0 < cY) (hcθ : 0 < cθ)
    (ha : StrictMono a) (ha' : ∀ i, (1 / 10 : ℝ) < a i ∧ a i < 1 / 5) :
    ∃ Lstar : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ) (hXK : X.K = K),
      Lstar ≤ L → f = Real.exp (L ^ (1 / 10 : ℝ)) → X.J = ⌊L ^ (0.01 : ℝ)⌋₊ →
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
      1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) →
      k.cmp = cmpM1 L A0 k.Y →
      (∀ i, X.w i = L ^ (a (Fin.cast hXK i))) →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).im = 0 ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ≤
          L ^ (-(2 * (R : ℝ) * G)) := by
  have hK1 : 1 ≤ K := by
    have h : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast h
  obtain ⟨v0, L4, hv0, hL4⟩ := v2.2.2 K hK1 a ha ha'
  obtain ⟨Lc, hcor⟩ :=
    AuditMainFinal.lww_corollary_smooth K G A0 cY cθ v0 ηm ψ hs hc hG hA0 hK hcY hcθ hv0
  refine ⟨max Lc L4, ?_⟩
  intro X k L f R hXK hL hf hJ hR hY hfY hlogY hcmp hw hband hη hηs hψ
  obtain ⟨hi, hii, -, hiv⟩ := hL4 L (le_trans (le_max_right _ _) hL)
  have hsep : ∀ i j, i < j → 2 * X.w i ≤ X.w j := by
    intro i j hij
    have hc' : Fin.cast hXK i < Fin.cast hXK j := hij
    rw [hw i, hw j]
    exact (hii _ _ hc').le
  have hBand : BandHyp X :=
    ⟨fun i p hp => ⟨((mem_of_eq X i 2 (hband i) p).1 hp).1, ((mem_of_eq X i 2 (hband i) p).1 hp).2.1⟩,
      disjoint_of_sep X 2 hband hsep⟩
  have hV : ∀ i, v0 ≤ Vb X i := by
    intro i
    rw [vb_eq X i 2 (hband i), hw i]
    exact hiv _
  have hwf : ∀ i, Real.log f ≤ X.w i := by
    intro i
    rw [hf, hw i]
    exact hi _
  exact hcor X k L f R hXK (le_trans (le_max_left _ _) hL) hf hJ hR hY hfY hlogY hcmp hBand hV hwf
    hη hηs hψ

/-- (eq:main) for the paper's bands at a fixed `c ≥ 2`: Mertens is proved, not assumed. -/
theorem eq_main_bands (K : ℕ) (A0 C θ cY cθ ηm c : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hc2 : 2 ≤ c) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R =
          (((moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re : ℝ) : ℂ) ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨v0, W0, hv0, hW0⟩ := v1.2.2 c hc2
  obtain ⟨Cmain, L0', h⟩ :=
    AuditMainFinal.eq_main_smooth K A0 C θ cY cθ v0 ηm ψ hs hc hK hA0 hC hθ0 hθ1 hcY hcθ hv0
  refine ⟨Cmain, max L0' (max 1 (Real.exp W0)), ?_⟩
  intro X k L f R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hband hsucc hw hη hηs hψ
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLW : Real.exp W0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have h1e : (1 : ℝ) ≤ 4 * C * K + 1 := by
    have : (0 : ℝ) ≤ 4 * C * K := mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)
    linarith
  have hLf : L ≤ f := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 h1e
    rw [Real.rpow_one] at this
    exact le_trans this hfL
  have hW0f : W0 ≤ Real.log f := by
    have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
    have h1 : W0 ≤ Real.log L := by
      have := Real.log_le_log (Real.exp_pos W0) hLW
      rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log hL0 hLf)
  have hw0 : ∀ i, 0 ≤ X.w i := fun i =>
    le_trans (Real.log_nonneg (le_trans hL1 hLf)) (hw i)
  have hsep : ∀ i j, i < j → c * X.w i ≤ X.w j := fun i j hij =>
    (sep_of_succ X c (by linarith) hw0 hsucc i j hij).le
  have hBand : BandHyp X :=
    ⟨fun i p hp => ⟨((mem_of_eq X i c (hband i) p).1 hp).1, ((mem_of_eq X i c (hband i) p).1 hp).2.1⟩,
      disjoint_of_sep X c hband hsep⟩
  have hV : ∀ i, v0 ≤ Vb X i := by
    intro i
    rw [vb_eq X i c (hband i)]
    exact hW0 _ (le_trans hW0f (hw i))
  exact h X k L f R hXK (le_trans (le_max_left _ _) hL) hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw
    hη hηs hψ

/-- Every hypothesis of `lww_corollary_bands` holds jointly above every threshold, with every `V_i > 0`. -/
theorem corollaryBands_nonvac (K : ℕ) (A0 cY cθ : ℝ) (hK : 1 ≤ K) (hcY : 0 < cY) (hcθ : 0 < cθ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) CompactWitness.psi ∧ HasCompactSupport CompactWitness.psi ∧
    CompactWitness.psi ≠ (fun _ => 0) ∧
    ∃ a : Fin K → ℝ, StrictMono a ∧ (∀ i, (1 / 10 : ℝ) < a i ∧ a i < 1 / 5) ∧
    ∀ Lstar : ℝ, ∃ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ) (hXK : X.K = K),
      1 ≤ X.J ∧ Lstar ≤ L ∧ f = Real.exp (L ^ (1 / 10 : ℝ)) ∧ X.J = ⌊L ^ (0.01 : ℝ)⌋₊ ∧
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ ∧ 1 ≤ k.Y ∧ f ≤ cY * k.Y ∧ Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) ∧
      k.cmp = cmpM1 L A0 k.Y ∧ (∀ i, X.w i = L ^ (a (Fin.cast hXK i))) ∧
      (∀ i, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
      (∀ x, |k.η x| ≤ 1) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = CompactWitness.psi ∧
      (∀ i, 0 < Vb X i) := by
  obtain ⟨a, ha, ha'⟩ := v2NonVac.2.2 K hK
  refine ⟨AuditMainFinal.psi_smooth, CompactWitness.psi_compact, AuditMainFinal.psi_ne, a, ha, ha', ?_⟩
  intro Lstar
  obtain ⟨v0, L4, hv0, hL4⟩ := v2.2.2 K hK a ha ha'
  obtain ⟨L3, h3⟩ := AuditMain.m3.2.2.2 cY cθ hcY hcθ
  set L : ℝ := max (max Lstar L3) (max L4 1) with hLdef
  have hL3 : L3 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLs : Lstar ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL4' : L4 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨Y, hY, hfY, hlogY⟩ := h3 L hL3
  have hJ1 : 1 ≤ ⌊L ^ (0.01 : ℝ)⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1 (by norm_num))
  obtain ⟨-, -, -, hiv⟩ := hL4 L hL4'
  let X : Data :=
    { K := K
      J := ⌊L ^ (0.01 : ℝ)⌋₊
      band := fun i => (Finset.range (⌊Real.exp (2 * L ^ (a i))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (L ^ (a i)) < (p : ℝ))
      w := fun i => L ^ (a i)
      ρ := (1 : ℝ) / 2
      Zz := NV342.Zz
      W := NV342.W }
  refine ⟨X, AuditMainNonVac.kn Y L A0, L, Real.exp (L ^ (1 / 10 : ℝ)), ⌈L ^ (1 / 2 : ℝ) / 2⌉₊, rfl,
    hJ1, hLs, rfl, rfl, rfl, hY, hfY, hlogY, rfl, fun _ => rfl, fun _ => rfl,
    AuditMainNonVac.eta_bound _ _ _, AuditMainNonVac.eta_supp _ _ _, rfl, ?_⟩
  intro i
  rw [vb_eq X i 2 rfl]
  exact lt_of_lt_of_le hv0 (hiv i)

/-- Every hypothesis of `eq_main_bands` holds jointly above every threshold, with every `V_i > 0`
(bands `w_i = (2c)^i log f`, so `w_{i+1} = 2c w_i > c w_i`). -/
theorem eqMainBands_nonvac (K : ℕ) (A0 C θ cY cθ c : ℝ) (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY) (hcθ : 0 < cθ) (hc2 : 2 ≤ c) :
    ContDiff ℝ (∞ : WithTop ℕ∞) CompactWitness.psi ∧ HasCompactSupport CompactWitness.psi ∧
    CompactWitness.psi ≠ (fun _ => 0) ∧
    ∃ ηm : ℝ, ∀ L0 : ℝ, ∃ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K ∧ 1 ≤ X.J ∧ L0 ≤ L ∧ 1 ≤ R ∧ (R : ℝ) ≤ L ^ C ∧ (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 ∧
      L ^ (4 * C * K + 1) ≤ f ∧ 1 ≤ k.Y ∧ f ≤ cY * k.Y ∧ Real.log k.Y ≤ cθ * L ^ θ ∧
      k.cmp = cmpM1 L A0 k.Y ∧
      (∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
      (∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) ∧ (∀ i, Real.log f ≤ X.w i) ∧
      (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = CompactWitness.psi ∧
      (∀ i, 0 < Vb X i) := by
  obtain ⟨v0, W0, hv0, hW0⟩ := v1.2.2 c hc2
  obtain ⟨-, -, -, ηm, h⟩ :=
    AuditMainFinal.eqMainSmooth_nonvac K A0 C θ cY cθ (1 / 2) hK hA0 hC hθ0 hθ1 hcY hcθ le_rfl
  refine ⟨AuditMainFinal.psi_smooth, CompactWitness.psi_compact, AuditMainFinal.psi_ne, ηm, ?_⟩
  intro L0
  obtain ⟨X, k, L, f, R, h1, hJ, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -, h14, h15, h16⟩ :=
    h (max L0 (max 2 (Real.exp W0)))
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h2
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL2
  have hLW : Real.exp W0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h2
  have h1e : (1 : ℝ) ≤ 4 * C * K + 1 := by
    have : (0 : ℝ) ≤ 4 * C * K := mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)
    linarith
  have hLf : L ≤ f := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 h1e
    rw [Real.rpow_one] at this
    exact le_trans this h6
  have hlogf : 0 < Real.log f := Real.log_pos (by linarith)
  have hW0f : W0 ≤ Real.log f := by
    have h1 : W0 ≤ Real.log L := by
      have := Real.log_le_log (Real.exp_pos W0) hLW
      rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log (by linarith) hLf)
  have hc1 : (1 : ℝ) ≤ 2 * c := by linarith
  let X' : Data :=
    { K := X.K
      J := X.J
      band := fun i => (Finset.range (⌊Real.exp (c * ((2 * c) ^ (i : ℕ) * Real.log f))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp ((2 * c) ^ (i : ℕ) * Real.log f) < (p : ℝ))
      w := fun i => (2 * c) ^ (i : ℕ) * Real.log f
      ρ := X.ρ
      Zz := X.Zz
      W := X.W }
  have hband' : ∀ i, X'.band i = (Finset.range (⌊Real.exp (c * X'.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X'.w i) < (p : ℝ)) := fun _ => rfl
  have hwf : ∀ i, Real.log f ≤ X'.w i := by
    intro i
    show Real.log f ≤ (2 * c) ^ (i : ℕ) * Real.log f
    exact le_mul_of_one_le_left hlogf.le (one_le_pow₀ hc1)
  have hsucc : ∀ i j : Fin X'.K, (i : ℕ) + 1 = j → c * X'.w i < X'.w j := by
    intro i j hij
    show c * ((2 * c) ^ (i : ℕ) * Real.log f) < (2 * c) ^ (j : ℕ) * Real.log f
    rw [← hij, pow_succ]
    have hpos : 0 < (2 * c) ^ (i : ℕ) * Real.log f := mul_pos (pow_pos (by linarith) _) hlogf
    nlinarith
  refine ⟨X', k, L, f, R, h1, hJ, le_trans (le_max_left _ _) h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hband', hsucc, hwf, h14, h15, h16, ?_⟩
  intro i
  rw [vb_eq X' i c (hband' i)]
  exact lt_of_lt_of_le hv0 (hW0 _ (le_trans hW0f (hwf i)))

end AuditMertensFinal
