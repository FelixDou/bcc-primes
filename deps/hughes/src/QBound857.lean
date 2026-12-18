import EngAsmPlan

/-!
# QBound857: local feasibility proof of `EngineAsm.Plan.QBound`

the paper lines 881, 1037, 1039, 1081; stage reduction steps (1) and (4).

`EngineAsm.Plan.QBound` is the frozen statement of `EngAsmPlan.lean`
(sha256 1df57d7e7a7551729a5e85b0611b5220ed988fa5f7708a46989155babe293031):
`AdmBasic → HBody → MajBodyIn → VIn → QEstimate`.
Fresh namespace; no definition is restated; the only import is the frozen plan file.

Constants, in the order of step (1): `F = 2D+2`, `E0 = F+2C+1`, `A0 = E0+2`,
`K0 = max 1 ⌈(2E0+2)/κ⌉₊`; `v0, v1` from `VIn` at `c` (`v1` replaced by `max v1 1`);
`Cflat0 = max (max 1 (20 (K0+3A0+E0+2))) Cm`, `Cm` the `Cflat0` of `MajBodyIn` at
`(K0, c, κ, θ, A0, C, E = F, cY = 4, cθ = K0, ηm, cX, v0, η0, ψ)`; then `Cflat`, then `ν`;
then `Ch1, x1` from `HBody` (at `ν`, `cY = 4`, `cθ = K0`, `Sa = 1`, `Sb = L^C`) and
`Ch2, x2` from `MajBodyIn`; `Ch = 3 max Ch1 0 + max Ch2 0`,
`x0 = max (max (max 2 x1) (max x2 x3)) (max cX (exp (exp (max W0 0))))`, where `x3` is
the threshold of `asym (2C+1+F)` and `W0` comes from `VIn`.
-/

namespace QBound857

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL
open EngineAsm EngineAsm.Plan

/-- The threshold for the term `x^(-1/4000)` of HBody: for every real `a` there is `x3`
with `log(log x) * a ≤ log x / 4000` for all `x ≥ x3`. -/
theorem asym (a : ℝ) : ∃ x3 : ℝ, ∀ x : ℝ, x3 ≤ x →
    Real.log (Real.log x) * a ≤ Real.log x * (1 / 4000) := by
  have h := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 1 / 4000)).def one_pos
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x3 (Real.exp 1), fun x hx => ?_⟩
  have he : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hb := hx3 x (le_trans (le_max_left _ _) hx)
  simp only [Real.norm_eq_abs] at hb
  rw [abs_of_nonneg (Real.rpow_nonneg hLpos.le _), abs_of_nonneg (Real.rpow_nonneg hxpos.le _),
    one_mul] at hb
  have h2 := Real.log_le_log (Real.rpow_pos_of_pos hLpos a) hb
  rw [Real.log_rpow hLpos, Real.log_rpow hxpos] at h2
  linarith

/-- Step (4), the bracket of HBody at `Sa = 1`, `Sb = L^C`:
`Ch P (1 L^C)^2 L (L^(-E0) + (L^(3A0+3) BF^(-1/3) + x^(-1/4000))) ≤ max Ch 0 * P * (3 L^(-F))`
when `BF = exp w0`, `w0 ≥ Cflat log L`, `L ≥ 1`, `E0 = F+2C+1`, `Cflat ≥ 3(2C+4+3A0+F)` and
`log L (2C+1+F) ≤ log x / 4000`. -/
theorem bracket_le (L x BF w0 C E0 A0 F Cflat Ch P : ℝ) (hL : 1 ≤ L) (hx : 0 < x)
    (hBF : BF = Real.exp w0) (hE0 : E0 = F + 2 * C + 1)
    (hCf : 3 * (2 * C + 4 + 3 * A0 + F) ≤ Cflat)
    (hw0 : Cflat * Real.log L ≤ w0)
    (hasym : Real.log L * (2 * C + 1 + F) ≤ Real.log x * (1 / 4000)) (hP : 0 ≤ P) :
    Ch * P * (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) * BF ^ (-(1 / 3 : ℝ)) +
      x ^ (-(1 / 4000 : ℝ)))) ≤ max Ch 0 * P * (3 * L ^ (-F)) := by
  subst hBF
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have h1 : (1 * L ^ C) ^ 2 * L = L ^ (2 * C + 1) := by
    rw [one_mul, sq, ← Real.rpow_add hLpos, show 2 * C + 1 = (C + C) + 1 by ring,
      Real.rpow_add hLpos (C + C) 1, Real.rpow_one]
  have t1 : L ^ (2 * C + 1) * L ^ (-E0) = L ^ (-F) := by
    rw [← Real.rpow_add hLpos, hE0]
    congr 1
    ring
  have t2 : L ^ (2 * C + 1) * (L ^ (3 * A0 + 3) * Real.exp w0 ^ (-(1 / 3 : ℝ))) ≤
      L ^ (-F) := by
    rw [← Real.exp_mul, Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hLpos,
      Real.rpow_def_of_pos hLpos, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hCf hlL, hw0]
  have t3 : L ^ (2 * C + 1) * x ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-F) := by
    rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hLpos,
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith [hasym]
  have hG0 : 0 ≤ (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
      Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := by
    rw [h1]
    exact mul_nonneg (Real.rpow_nonneg hLpos.le _) (add_nonneg (Real.rpow_nonneg hLpos.le _)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hLpos.le _)
        (Real.rpow_nonneg (Real.exp_pos _).le _)) (Real.rpow_nonneg hx.le _)))
  have hG3 : (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
      Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) ≤ 3 * L ^ (-F) := by
    rw [h1, mul_add, mul_add]
    linarith [t1, t2, t3]
  calc Ch * P * (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))
      = (Ch * P) * ((1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
    _ ≤ (max Ch 0 * P) * ((1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) hG0
    _ ≤ (max Ch 0 * P) * (3 * L ^ (-F)) :=
        mul_le_mul_of_nonneg_left hG3 (mul_nonneg (le_max_right _ _) hP)

/-- The frozen `EngineAsm.Plan.QBound` of `EngAsmPlan.lean`. -/
theorem qBound : QBound := by
  unfold QBound QEstimate
  intro hAdm hH hMaj hV
  intro c κ θ C D cX hc hκ hθ hθκ hC hD hcX
  intro F E0 A0 K0
  have hFdef : F = 2 * D + 2 := rfl
  have hE0def : E0 = F + 2 * C + 1 := rfl
  have hA0def : A0 = E0 + 2 := rfl
  have hK0 : 1 ≤ K0 := le_max_left _ _
  have hFpos : 0 < F := by linarith
  have hE0 : 0 < E0 := by linarith
  have hA0 : 1 ≤ A0 := by linarith
  have hE0A0 : E0 + 1 < A0 := by linarith
  have hK0pos : (0 : ℝ) < (K0 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hK0)
  have hK0nn : (0 : ℝ) ≤ (K0 : ℝ) := hK0pos.le
  have hK0κ : 2 * E0 + 2 ≤ κ * (K0 : ℝ) := by
    have h1 : (2 * E0 + 2) / κ ≤ (⌈(2 * E0 + 2) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 * E0 + 2) / κ⌉₊ : ℝ) ≤ (K0 : ℝ) := Nat.cast_le.2 (le_max_right _ _)
    have h3 := (div_le_iff₀ hκ).1 (le_trans h1 h2)
    linarith
  refine ⟨hK0, hE0, hA0, hE0A0, hK0κ, ?_⟩
  intro η0 ψ ηm ψm T0 hCut
  obtain ⟨_hηm, _hψm, _hT0, hη0s, _hη0c, hη0z, _hη0b, _hη0p, hψs, hψc, hψb, hψT, hψ1⟩ := hCut
  obtain ⟨v0, v1, W0, hv0, hVb⟩ := hV c hc
  refine ⟨v0, max v1 1, hv0, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  obtain ⟨Cm, hCm⟩ := hMaj K0 hK0 c κ θ A0 C F 4 (K0 : ℝ) ηm cX v0 η0 ψ hη0s hη0z hψs hψc
    hc hκ hθ hθκ hA0 hC hFpos (by norm_num) hK0pos hcX hv0
  refine ⟨max (max 1 (20 * ((K0 : ℝ) + 3 * A0 + E0 + 2))) Cm,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro Cflat hCflat ν hν
  have hCf1 : 1 ≤ Cflat := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCflat
  have hCf20 : 20 * ((K0 : ℝ) + 3 * A0 + E0 + 2) ≤ Cflat :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCflat
  have hCfm : Cm ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCf3 : 3 * (2 * C + 4 + 3 * A0 + F) ≤ Cflat := by
    nlinarith [hCf20, hK0nn, hA0, hE0, hE0def]
  obtain ⟨Ch1, x1, hH1⟩ := hH ν K0 hK0 c κ θ A0 E0 Cflat 4 (K0 : ℝ) ηm ψm T0 v0 ψ
    hψs hψc hψb hψT hψ1 hν hc hκ hθ hθκ hE0 hE0A0 hK0κ hCf20 (by norm_num) hK0pos hv0
  obtain ⟨Ch2, x2, hM2⟩ := hCm Cflat hCfm ν hν
  obtain ⟨x3, hx3⟩ := asym (2 * C + 1 + F)
  refine ⟨3 * max Ch1 0 + max Ch2 0,
    max (max (max 2 x1) (max x2 x3)) (max cX (Real.exp (Real.exp (max W0 0)))),
    add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (le_max_right _ _),
    le_trans (le_max_left 2 x1) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx X hX k M N ξ α β hRoot hkη hJ hM hN hMN hξ hAdmα hβ hβb
  -- the thresholds
  have hxa : max (max 2 x1) (max x2 x3) ≤ x := le_trans (le_max_left _ _) hx
  have hxb : max cX (Real.exp (Real.exp (max W0 0))) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxa
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxa
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxa
  have hxcX : cX ≤ x := le_trans (le_max_left _ _) hxb
  have hxW : Real.exp (Real.exp (max W0 0)) ≤ x := le_trans (le_max_right _ _) hxb
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxW
  have hLW : Real.exp (max W0 0) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxW
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x := le_trans (Real.one_le_exp (le_max_right _ _)) hLW
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hlLW : max W0 0 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) hLW
    rwa [Real.log_exp] at this
  have hlL0 : 0 ≤ Real.log (Real.log x) := le_trans (le_max_right _ _) hlLW
  -- what RootHyp gives
  obtain ⟨⟨hband, _hspace, hstart, _hJle, hY1, _hBF⟩, _hup, _hlogY, _hcmp, _hηb, _hηz, _hψeq⟩ :=
    id hRoot
  -- VIn at c: v0 ≤ V_i ≤ v1, since w_i ≥ Cflat log L ≥ log L ≥ max W0 0 ≥ W0
  have hVi : ∀ i : Fin X.K, v0 ≤ Vb X i ∧ Vb X i ≤ v1 := by
    intro i
    apply hVb X i (hband i)
    have h1 : Real.log (Real.log x) ≤ Cflat * Real.log (Real.log x) :=
      le_mul_of_one_le_left hlL0 hCf1
    linarith [hstart i, le_max_left W0 0]
  have hv0i : ∀ i : Fin X.K, v0 ≤ Vb X i := fun i => (hVi i).1
  refine ⟨fun i => ⟨(hVi i).1, le_trans (hVi i).2 (le_max_left _ _)⟩, ?_⟩
  -- AdmBasic: support in (M, 2M] and |α| ≤ 1
  obtain ⟨hαs, hαb⟩ := hAdm x κ M α hAdmα
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hMN2 : M * N ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc M * N ≤ cX * x := hMN
      _ ≤ x * x := mul_le_mul_of_nonneg_right hxcX hxpos.le
      _ = x ^ 2 := by ring
  have hP : 0 ≤ k.Y * M * N :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hY1) hMpos.le) hNpos.le
  -- the two halves
  have hHB := hH1 x hx1 X hX k M N 1 (Real.log x ^ C) ξ α β hRoot hJ hv0i hM hN hMN2 hξ
    (fun m hm => ⟨(hαs m hm).1.le, (hαs m hm).2⟩) hαb
    (fun s hs => ⟨(hβ s hs).1.le, (hβ s hs).2.1, (hβ s hs).2.2⟩) hβb
  have hMB := hM2 x hx2 X hX k M N ξ α β hRoot hkη hv0i hM hN hMN hξ hAdmα hβ hβb
  have hBr := bracket_le (Real.log x) x (BFirst K0 hK0 X hX)
    (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) C E0 A0 F Cflat Ch1 (k.Y * M * N)
    hL1 hxpos rfl hE0def hCf3 (hstart _) (hx3 x hx3') hP
  have hMaj' : ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
      max Ch2 0 * (k.Y * M * N) * Real.log x ^ (-F) :=
    le_trans hMB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
      (Real.rpow_nonneg hLpos.le _))
  calc ‖QXi X k ν M N ξ α β‖
      = ‖(QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β) +
          QMaj X k (Real.log x) A0 ν M N ξ α β‖ := by rw [sub_add_cancel]
    _ ≤ ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ +
          ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ := norm_add_le _ _
    _ ≤ max Ch1 0 * (k.Y * M * N) * (3 * Real.log x ^ (-F)) +
          max Ch2 0 * (k.Y * M * N) * Real.log x ^ (-F) := add_le_add (le_trans hHB hBr) hMaj'
    _ = (3 * max Ch1 0 + max Ch2 0) * (k.Y * M * N) * Real.log x ^ (-F) := by ring

end QBound857
