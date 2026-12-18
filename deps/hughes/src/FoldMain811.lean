import FoldMainCore811
-- unit: ArcIntMain795.lean (sha256 6969f49b0a274aff...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. `ArcsFold.ArcsMJ.ArcIntMain` (the paper line 1066): the central rectangle, from ArcL2BBody at
Bt = Bd + 2, Bm = Bd, Ad = (A + Bd + 1)/2, through `main_core`.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

theorem arcIntMain : ArcsFold.ArcsMJ.ArcIntMain := by
  intro hL2B K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA hcY hcX
    hv0 j
  have hAd : 0 < (A + Bd + 1) / 2 := by linarith
  obtain ⟨Cf0, hCf⟩ := hL2B K0 hK0 c κ θ Bq (Bd + 2) Bd C ((A + Bd + 1) / 2) cY cX v0 η0 hη0 hsupp
    hc hκ0 hκ1 hθ0 hθ1 hBq (by linarith) hBd hC hAd hcY hcX hv0
  refine ⟨Cf0, fun Cflat hCflat => ?_⟩
  obtain ⟨Kb, xb, hKb⟩ := hCf Cflat hCflat
  refine ⟨2 * max Kb 1, max xb (Real.exp 2), ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2' hF hFb
  have hxe : Real.exp 2 ≤ x := le_of_max_le_right hx
  have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hx1 : 1 ≤ x := le_trans he2 hxe
  have hL : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hx16 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM1 : 1 ≤ M := le_trans hx16 hMx
  have hN1 : 1 ≤ N := le_trans hx16 hNx
  have hMN1 : 1 ≤ M * N := by nlinarith
  have hY1 : 1 ≤ k.Y := hB.2.2.2.2.1
  have hZ : 0 < k.Y * (M * N) := by positivity
  have hb1 := hKb x (le_of_max_le_left hx) X hX k M N μ1 q s1 χm1 χk1 ρ1 α1 β1 hB hw hv hq1 hq2
    hs1 hs1' hMx hNx hMN hμ1 hρ1 hα1 hβ1 hβ1'
  have hb2 := hKb x (le_of_max_le_left hx) X hX k M N μ2 q s2 χm2 χk2 ρ2 α2 β2 hB hw hv hq1 hq2
    hs2 hs2' hMx hNx hMN hμ2 hρ2 hα2 hβ2 hβ2'
  have hsq : ∀ (μ : ℝ) (ρ : ℕ → ℂ) (s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
      (t : ℝ), ‖Bl X k.Y η0 μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 =
      ‖Qp X k.Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2 := by
    intro μ ρ s0 χm χk α β t
    simp only [Qp, norm_mul, mul_pow]
  simp only [hsq] at hb1 hb2
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hKm : 0 < max Kb 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs1R : (0 : ℝ) < (s1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2R : (0 : ℝ) < (s2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDpos : 0 < L ^ Bd := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hCF, hFle⟩ := F_le F CF (L ^ Bd) j hDpos hFb
  set E : ℝ := L ^ (-(2 * ((A + Bd + 1) / 2))) with hEdef
  have hE0 : 0 < E := Real.rpow_pos_of_pos hL0 _
  set a : ℝ := max Kb 1 * E / (s1 : ℝ) with hadef
  set b : ℝ := max Kb 1 * E / (s2 : ℝ) with hbdef
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ha : (∫ t in (-(M * N * L ^ (Bd + 2)))..(M * N * L ^ (Bd + 2)),
      ‖Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t‖ ^ 2) ≤ a := by
    refine le_trans hb1 ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le) hs1R.le
  have hb : (∫ t in (-(M * N * L ^ (Bd + 2)))..(M * N * L ^ (Bd + 2)),
      ‖Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 t‖ ^ 2) ≤ b := by
    refine le_trans hb2 ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le) hs2R.le
  have hR0 : 0 ≤ L ^ (Bd + 1) := Real.rpow_nonneg hL0.le _
  have hpow : L ^ (Bd + 2) = L ^ (Bd + 1) * L := by
    rw [show Bd + 2 = (Bd + 1) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
  have hT0 : 0 ≤ M * N * L ^ (Bd + 1) := by positivity
  have hTT : M * N * L ^ (Bd + 1) ≤ M * N * L ^ (Bd + 2) := by
    rw [hpow]
    have h1 : L ^ (Bd + 1) ≤ L ^ (Bd + 1) * L := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hRT : L ^ (Bd + 1) + M * N * L ^ (Bd + 1) ≤ M * N * L ^ (Bd + 2) := by
    rw [hpow]
    have e : M * N * (L ^ (Bd + 1) * L) - (L ^ (Bd + 1) + M * N * L ^ (Bd + 1)) =
        L ^ (Bd + 1) * ((M * N - 1) * (L - 1) + (L - 2)) := by ring
    have h1 : 0 ≤ (M * N - 1) * (L - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ L ^ (Bd + 1) * ((M * N - 1) * (L - 1) + (L - 2)) :=
      mul_nonneg hR0 (by linarith)
    linarith
  have core := main_core (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
    (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
    (cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) F hF (M * N)
    (fun s : ℝ => ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)))
    (cont_phase _ hZ) (norm_phase _ hZ) CF (L ^ (Bd + 1)) (M * N * L ^ (Bd + 1))
    (M * N * L ^ (Bd + 2)) a b hCF hR0 hT0 hTT hRT hFle ha hb ha0 hb0
  have hE : L ^ (Bd + 1) * E = L ^ (-A) := by
    rw [hEdef, ← Real.rpow_add hL0]
    congr 1
    ring
  have hsab : Real.sqrt (a * b) = max Kb 1 * E / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by
    have : a * b = (max Kb 1 * E) ^ 2 / ((s1 : ℝ) * (s2 : ℝ)) := by
      rw [hadef, hbdef]
      field_simp
    rw [this, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  intro H Rcut
  refine ⟨core.1, le_trans core.2 (le_of_eq ?_)⟩
  rw [hsab, ← hE]
  ring

end ArcIntFold811
