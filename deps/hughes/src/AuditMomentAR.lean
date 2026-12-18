import AuditRoot
import AuditEngineMoment

/-!
Outside audit of Root, part 2: (eq:momentar), the paper lines 1004-1011.

`RootProbe.pointwise` and `RootProbe.momentar` are the top-level audit's composition, written before the stage with
the three inputs as hypotheses. Here the hypotheses are discharged by the closed proofs:
`AuditEngineMoment.eq_main_bandsG` (thm:moment for the per-list moments), `AuditRoot.n12` (target A) and
`AuditRoot.n15` (target R).
-/

open Reg Count Dirty Engine EngineRoot
open scoped ContDiff

namespace RootProbe

/-- `AuditEngineMoment.sumG` is `EngineRoot.sumG` (same body). -/
example (X : Data) (k : Kern) (R : ℕ) :
    EngineRoot.sumG X k R = ∑ G ∈ Finset.univ.filter (IsG (setup X)),
      (momentG (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R G).re := rfl

/-- The statement of `AuditEngineMoment.eq_main_bandsG`, copied. -/
def MG : Prop :=
  ∀ (K : ℕ) (A0 C θ cY cθ ηm c : ℝ) (ψ : ℝ → ℝ)
    (_ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (_ : HasCompactSupport ψ)
    (_ : 1 ≤ K) (_ : 0 < A0) (_ : 0 < C) (_ : 0 < θ) (_ : θ < 1) (_ : 0 < cY)
    (_ : 0 < cθ) (_ : 2 ≤ c),
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      0 ≤ sumG X k R ∧
        sumG X k R ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)))

/-- Line 1008: at the engine's parameters, `∑_G M_R^{(G)} ≤ L^{-2RE_0}` at every real root. -/
theorem pointwise (hM : MG) (hA : EngineRoot.A) (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ θ A0 E0 Cflat cY cθ ηm : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hcs : HasCompactSupport ψ)
    (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 2 ≤ κ * K0) (hCf : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat)
    (hcY : 0 < cY) (hcθ : 0 < cθ) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (X : Data) (hX : X.K = K0) (k : Kern) (R : ℕ) (Xr : Data)
      (ν : ℤ) (A B T s t0 r : ℝ),
      RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k → X.J = ⌊L ^ κ⌋₊ →
      R = ⌈L ^ (θ + 2 * κ)⌉₊ → IsRootData X ν A B T s t0 r Xr →
      (0 ≤ sumG Xr k R ∧ sumG Xr k R ≤ L ^ (-(2 * (R : ℝ) * E0))) ∧
        Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0)) := by
  have hA0' : 0 < A0 := by linarith
  have hθ1 : θ < 1 := by linarith
  obtain ⟨Cmain, L1, hmain⟩ := hM K0 A0 1 θ cY cθ ηm c ψ hs hcs hK0 hA0' one_pos hθ hθ1 hcY hcθ hc
  obtain ⟨L2, hAr⟩ := hA K0 κ θ A0 E0 Cflat Cmain hK0 hκ hθ hθκ hE0 hA0 hKE hCf
  refine ⟨max L1 (max L2 2), ?_⟩
  intro L hL X hX k R Xr ν A B T s t0 r hyp hJ hR hroot
  have hL1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLtwo : (2 : ℝ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  obtain ⟨⟨hband, hU5, hstart, -, hY1, hfY⟩, -, hlogY, hcmp, hη, hηs, hψ⟩ := hyp
  have hCfpos : 0 < Cflat := by
    have : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    nlinarith
  have hw : ∀ i : Fin X.K, 0 < X.w i := fun i =>
    lt_of_lt_of_le (mul_pos hCfpos hlogL) (hstart i)
  obtain ⟨hR1, hRL, hq, hfL, hbound, hexp⟩ := hAr L hL2 X.J R (L ^ Cflat) hJ hR le_rfl
  have hfdef : L ^ Cflat = Real.exp (Cflat * Real.log L) := by
    rw [Real.rpow_def_of_pos hLpos, mul_comm]
  have hfle : L ^ Cflat ≤ cY * k.Y := by
    refine le_trans ?_ hfY
    rw [hfdef]
    exact Real.exp_le_exp.2 (hstart _)
  have hlogf : ∀ i : Fin X.K, Real.log (L ^ Cflat) ≤ X.w i := by
    intro i
    rw [hfdef, Real.log_exp]
    exact hstart i
  have hsucc : ∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j := by
    intro i j hij
    have h8 := hU5 i j hij
    have hwi := hw i
    nlinarith
  obtain ⟨Z, W, -, rfl⟩ := hroot
  obtain ⟨hS0, hS⟩ := hmain ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k L (L ^ Cflat) R hX hL1 hR1 hRL hq
    hfL hY1 hfle hlogY hcmp hband hsucc hlogf hη hηs hψ
  refine ⟨⟨hS0, ?_⟩, hexp⟩
  have hSle := le_trans hS hbound
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  set S := sumG ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k R with hSdef
  have h1 : S = (S ^ ((1 : ℝ) / (2 * R))) ^ ((2 : ℝ) * R) := by
    rw [← Real.rpow_mul hS0]
    have : (1 : ℝ) / (2 * R) * (2 * R) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [h1]
  have h2 : (L ^ (-E0)) ^ ((2 : ℝ) * R) = L ^ (-(2 * (R : ℝ) * E0)) := by
    rw [← Real.rpow_mul hLpos.le]
    congr 1
    ring
  rw [← h2]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hSle (by positivity)

/-- (eq:momentar), up to the volume of the box. -/
theorem momentar (hM : MG) (hA : EngineRoot.A) (hR : EngineRoot.R) (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hcs : HasCompactSupport ψ)
    (hψm : ∀ x, |ψ x| ≤ ψm) (hT0 : ∀ x, T0 < |x| → ψ x = 0)
    (hν : ν ≠ 0) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 2 ≤ κ * K0) (hCf : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat)
    (hcY : 0 < cY) (hcθ : 0 < cθ) :
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ → R = ⌈Real.log x ^ (θ + 2 * κ)⌉₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
          A * B * ((MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) + 1) *
            Real.log x ^ (-(2 * (R : ℝ) * E0)) := by
  have hA0' : (1 : ℝ) ≤ A0 := by linarith
  have hCfpos : 0 < Cflat := by
    have : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    nlinarith
  obtain ⟨Cpos0, hRr⟩ := hR ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψm T0 ψ hν hc hκ hθ hθκ hA0' hCfpos hcY hcθ
    hψm hT0
  obtain ⟨L0, hpt⟩ := pointwise hM hA K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψ hs hcs hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ
  refine ⟨Cpos0, fun Cpos hCpos => ?_⟩
  obtain ⟨x0, hx0⟩ := hRr Cpos hCpos
  refine ⟨max x0 (max (Real.exp L0) 3), ?_⟩
  intro x hx X hX k A B R Xf hyp hJ hRd hAx hBx hfam
  have hxx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp L0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL0 : L0 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L0) hxe
    rwa [Real.log_exp] at this
  have hRle : (R : ℝ) ≤ Real.log x ^ (θ + 2 * κ) + 1 := by
    rw [hRd]
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg (Real.log_nonneg hx1) _)).le
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hR1 : 1 ≤ R := by
    rw [hRd]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlogpos _)).ne'
  obtain ⟨-, hnorm⟩ := hx0 x hxx0 X hX k A B R Xf hyp hR1 hRle hAx hBx hfam
  set Lr := Real.log x ^ (-(2 * (R : ℝ) * E0)) with hLr
  have hApos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hAx
  have hBpos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hBx
  have hvol : MeasureTheory.volume rootBox < ⊤ := by
    refine lt_of_le_of_lt (MeasureTheory.measure_mono (t := Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ Set.Icc 0 1) ?_)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top
    exact Set.prod_mono subset_rfl (Set.prod_mono subset_rfl Set.Ico_subset_Icc_self)
  have hptw : ∀ p ∈ rootBox, ‖sumG (Xf p.1 p.2.1 p.2.2) k R‖ ≤ Lr := by
    rintro ⟨s, t0, r⟩ ⟨hs', ht', hr'⟩
    obtain ⟨⟨h0, h1⟩, -⟩ := hpt (Real.log x) hL0 X hX k R _ ν A B _ s t0 r hyp hJ hRd
      (hfam s t0 r hs'.1 hs'.2 ht'.1 ht'.2 hr'.1 hr'.2)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hI := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol hptw
  have hxexp : x ^ (-(1 / 4000 : ℝ)) ≤ Lr := by
    obtain ⟨Z, W, hZ, hXr⟩ := hfam 1 1 0 le_rfl (by norm_num) le_rfl (by norm_num) le_rfl one_pos
    have := (hpt (Real.log x) hL0 X hX k R _ ν A B _ 1 1 0 hyp hJ hRd ⟨Z, W, hZ, hXr⟩).2
    rwa [Real.exp_log hxpos] at this
  have hpi : 0 < Real.pi ^ 2 / 6 := by positivity
  set I := ∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k R with hIdef
  have hcI : ‖((A * B / (Real.pi ^ 2 / 6) * I : ℝ) : ℂ)‖ ≤
      A * B / (Real.pi ^ 2 / 6) * (Lr * MeasureTheory.volume.real rootBox) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have htri := norm_sub_norm_le (momentA X k (Real.log x) A0 ν A B R)
    ((A * B / (Real.pi ^ 2 / 6) * I : ℝ) : ℂ)
  have hABx : A * B * x ^ (-(1 / 4000 : ℝ)) ≤ A * B * Lr :=
    mul_le_mul_of_nonneg_left hxexp (by positivity)
  have : ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
      A * B / (Real.pi ^ 2 / 6) * (Lr * MeasureTheory.volume.real rootBox) + A * B * Lr := by
    linarith
  refine le_trans this (le_of_eq ?_)
  simp only [MeasureTheory.measureReal_def]
  field_simp

end RootProbe

namespace AuditMomentAR

theorem mg : RootProbe.MG := AuditEngineMoment.eq_main_bandsG

/-- Line 1008 at every real root, with no hypothesis left. -/
theorem pointwise : type_of% (RootProbe.pointwise mg AuditRoot.n12) :=
  RootProbe.pointwise mg AuditRoot.n12

/-- (eq:momentar), up to the volume of the box, with no hypothesis left. -/
theorem momentar : type_of% (RootProbe.momentar mg AuditRoot.n12 AuditRoot.n15) :=
  RootProbe.momentar mg AuditRoot.n12 AuditRoot.n15

end AuditMomentAR
